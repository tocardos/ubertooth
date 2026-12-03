/*
 * ubertooth-newscan.c
 *
 * Derived from ubertooth-scan.c (Copyright 2012-2013 Dominic Spill,
 * extra_info() derived from hcitool, Copyright (C) 2002-2010 Marcel Holtmann)
 *
 * PASSIVE-ONLY on the Ubertooth side: never uses BlueZ's active inquiry
 * scan (hci_inquiry). All discovery is passive, over the air. HCI is only
 * used (see -x) to resolve the name of an address once Ubertooth has
 * passively cracked its UAP.
 *
 * Design note (v2): earlier versions of this tool drove discovery off
 * btbb's internal "survey" mechanism (btbb_process_packet(pkt, NULL) +
 * btbb_next_survey_result()). That mechanism is a *consuming* iterator:
 * reading a result pops it, so draining it while several piconets are
 * being tracked concurrently throws away in-progress UAP-cracking state
 * for piconets you haven't fully resolved yet.
 *
 * This version instead keeps its own persistent btbb_piconet* per LAP
 * (the same pattern mainline `ubertooth-rx -l <LAP>` uses for a single
 * known LAP: btbb_piconet_new() + btbb_init_piconet() + repeatedly
 * btbb_process_packet(pkt, pn)), just applied automatically to every LAP
 * heard. Because we own the object, we can read btbb_piconet_get_uap()
 * at any time without consuming or resetting anything, and multiple
 * piconets accumulate evidence fully independently of one another.
 * btbb_init_survey()/btbb_next_survey_result() are not used at all.
 *
 * Other behaviour:
 *   - the local hci0 adapter's own address is blacklisted (by UAP+LAP)
 *   - a "seen" set persists for the whole run, so an address is only
 *     ever dispatched for inquiry once
 *   - resolved-and-dispatched piconet objects are freed immediately;
 *     unresolved ones that go quiet for -r seconds are swept and freed
 *     too, so memory still doesn't grow unbounded from noise/bad LAPs --
 *     but a piconet that's still receiving traffic is NEVER touched,
 *     no matter how long it takes to crack or how many others are
 *     being tracked at the same time
 *   - SIGUSR1 toggles inquiry on/off live, without restarting
 *   - stdout is line-buffered and emits tagged events (DISCOVERED,
 *     BLACKLISTED, INQUIRY_START, INQUIRY_DONE, INQUIRY_SKIPPED, RAW,
 *     PKTTYPE_SEEN, PKTSTATS) so an external controller (e.g. a Python
 *     wrapper) can tail it
 *   - a closing SUMMARY block (and, if -Z is given, the same data over
 *     a ZeroMQ PUB socket) lists every LAP/UAP/name found during the run
 *   - with -Z <endpoint>, every decoded BR/EDR packet is published live
 *     using the radar.js JSON shape (lap/uap/channel/pkt_flag/role/rssi/
 *     snr/cfo/cfo_diff/pdu/name). LAP is sent as soon as an access code
 *     is found; fields that require more decoding are filled when available.
 *   - PKTSTATS is printed on the same cadence as -d (and once more at
 *     exit): a running count of every USB packet the firmware has
 *     handed us, broken down by type (BR/LE/LE_PROMISC/MESSAGE/
 *     KEEP_ALIVE/SPECAN/EGO) plus how many BR packets were firmware-
 *     flagged DISCARD. PKTTYPE_SEEN fires once the first time any
 *     non-BR type shows up, so it's obvious the moment the Ubertooth
 *     picks up BLE traffic while sweeping for BR/EDR -- those packets
 *     are still never fed to UAP cracking, this is purely informational
 *   - extra_info()'s extended per-device info (LMP version, features,
 *     manufacturer, AFH map) needs an ACL connection, which needs root
 *     or CAP_NET_RAW+CAP_NET_ADMIN; without it we skip that part and
 *     say so once, rather than printing a connection error per device.
 *     Name resolution doesn't need a connection and always works.
 *
 * Detection-accuracy note: the packet callback (cb_scan_track, below)
 * now applies the same gatekeeping as libubertooth's cb_rx() -- the
 * callback actually used by `ubertooth-rx -z` survey mode. Earlier
 * versions of this file fed every USB packet straight into
 * btbb_find_ac()/btbb_process_packet() without checking rx->pkt_type
 * or rx->status, and without telling libbtbb the modulation/transport
 * to assume. That let BLE packets and firmware-flagged-unreliable
 * (DISCARD) packets pollute UAP cracking's CRC/HEC voting, which is
 * what caused a wrong UAP to win the vote before the real one did.
 *
 * This file is free software, same terms as the original (GPLv2+).
 */

#include <stdlib.h>
#include <unistd.h>
#include <stdio.h>
#include <string.h>
#include <signal.h>
#include <time.h>
#include <pthread.h>
#include <errno.h>

#include <bluetooth/bluetooth.h>
#include <bluetooth/hci.h>
#include <bluetooth/hci_lib.h>
#include <sys/socket.h>
#include <sys/ioctl.h>

#include "ubertooth.h"
#include "ubertooth_callback.h"
#include <btbb.h>
#include <getopt.h>
#include <zmq.h>


/*----------------------------------------------------------------------*/
/* from ubertooth_callback to asses rssi and snr						*/
/*----------------------------------------------------------------------*/
static int8_t cc2400_rssi_to_dbm( const int8_t rssi )
{
	/* models the cc2400 datasheet fig 22 for 1M as piece-wise linear */
	if (rssi < -48) {
		return -120;
	}
	else if (rssi <= -45) {
		return 6*(rssi+28);
	}
	else if (rssi <= 30) {
		return (int8_t) ((99*((int)rssi-62))/110);
	}
	else if (rssi <= 35) {
		return (int8_t) ((60*((int)rssi-35))/11);
	}
	else {
		return 0;
	}
}

#ifndef MIN
#define MIN(a,b) ((a) < (b) ? (a) : (b))
#endif
#ifndef MAX
#define MAX(a,b) ((a) > (b) ? (a) : (b))
#endif

#define RSSI_HISTORY_LEN 10

/* Ignore packets with a SNR lower than this in order to reduce
 * processor load.  TODO: this should be a command line parameter. */

static int8_t rssi_history[NUM_BREDR_CHANNELS][RSSI_HISTORY_LEN] = {{INT8_MIN}};

static void determine_signal_and_noise( usb_pkt_rx *rx, int8_t * sig, int8_t * noise )
{
	int8_t * channel_rssi_history = rssi_history[rx->channel];
	int i;

	/* Shift history and append current max -- this window is a
	 * per-*channel* activity/noise-floor estimate. It naturally mixes
	 * in samples from whatever else hops onto this channel index
	 * (other devices, noise bursts), so it must NOT be reported as
	 * "the" signal strength of the specific packet being processed --
	 * that produces large, uncorrelated RSSI jumps for a device that
	 * hasn't moved. Keep it here only to inform the noise floor. */
	memmove(channel_rssi_history,
	        channel_rssi_history+1,
	        RSSI_HISTORY_LEN-1);
	channel_rssi_history[RSSI_HISTORY_LEN-1] = rx->rssi_max;


	/* Signal: max over the last RSSI_HISTORY_LEN packets seen on this
	 * channel. This is the same smoothing ubertooth-rx uses -- it's
	 * what keeps the reported value from jumping on every single
	 * packet's own noisy instantaneous reading. */
	int8_t rssi = channel_rssi_history[0];
	for (i = 1; i < RSSI_HISTORY_LEN; i++)
		rssi = MAX(rssi, channel_rssi_history[i]);
	*sig = cc2400_rssi_to_dbm( rssi );
 
	/* Noise: this packet's own average reading. */
	*noise = cc2400_rssi_to_dbm( rx->rssi_avg );
	/* Signal: THIS packet's own instantaneous reading, corrected via
	 * the CC2400 piecewise-linear curve. This is what should vary with
	 * this specific transmitter's distance/power, not a windowed max
	 * shared across every other transmission seen on the channel. */
	//*sig = cc2400_rssi_to_dbm( (rx->rssi_max+rx->rssi_min)/2 );
	//*sig = cc2400_rssi_to_dbm( rx->rssi_avg );
	/* Noise floor: smoothed low end of recent activity on this
	 * channel. Using the window's minimum (rather than rx->rssi_avg,
	 * which conflates "quiet" and "mid-packet strong signal" samples)
	 * gives a steadier floor estimate for computing SNR. */
	//int8_t floor = channel_rssi_history[0];
	//for (i = 1; i < RSSI_HISTORY_LEN; i++)
	//	floor = MIN(floor, channel_rssi_history[i]);
	//*noise = cc2400_rssi_to_dbm( floor );
}



/* ------------------------------------------------------------------ */
/* Globals                                                             */
/* ------------------------------------------------------------------ */

static int g_dev_handle;
static int g_dev_id;

/* Toggled live by SIGUSR1. Starts equal to whatever -x set. */
static volatile sig_atomic_t inquiry_enabled = 0;

/* ---- ZMQ live-streaming publisher. NULL unless -Z <endpoint> was
 * given. A ZMQ socket must not be used concurrently from more than
 * one thread, and we publish both from the main thread (on
 * DISCOVERED) and from inquiry_worker (on name resolution), so all
 * publishes go through zmq_mutex. */
static void *zmq_ctx = NULL;
static void *zmq_pub = NULL;
static pthread_mutex_t zmq_mutex = PTHREAD_MUTEX_INITIALIZER;

/* Optional Classic Bluetooth PCAP capture, using the same libbtbb PCAP
 * writer/API as ubertooth-rx -q.  The resulting file uses
 * LINKTYPE_BLUETOOTH_BREDR_BB (DLT 255), so Wireshark can interpret the
 * Ubertooth BR/EDR pseudo-header and decoded baseband packet. */
static btbb_pcap_handle *pcap_handle = NULL;

// structure to hold the metrics for a received packet, including signal strength, noise level, and SNR
typedef struct rx_metrics {
    const usb_pkt_rx *rx;   /* original firmware packet */
    int8_t signal_dbm;      /* cc2400_rssi_to_dbm corrected */
    int8_t noise_dbm;       /* IIR noise floor */
    int8_t snr_db;          /* signal - noise */
    int    rssi_valid;      /* rx->rssi_count != 0 */
} rx_metrics_t;

/* Minimal JSON string escaping -- good enough for BD device names,
 * which are attacker-controlled and may contain quotes/backslashes/
 * control bytes. Truncates silently if `out` is too small. */
static void json_escape(const char *in, char *out, size_t outlen)
{
	size_t o = 0;
	if (!in) in = "";
	for (; *in && o + 2 < outlen; in++) {
		unsigned char c = (unsigned char) *in;
		if (c == '"' || c == '\\') {
			out[o++] = '\\';
			out[o++] = (char) c;
		} else if (c < 0x20) {
			if (o + 6 >= outlen) break;
			o += (size_t) snprintf(out + o, outlen - o, "\\u%04x", c);
		} else {
			out[o++] = (char) c;
		}
	}
	out[o] = '\0';
}

static void zmq_publish(const char *json)
{
	if (!zmq_pub) return;
	pthread_mutex_lock(&zmq_mutex);
	zmq_send(zmq_pub, json, strlen(json), ZMQ_DONTWAIT);
	pthread_mutex_unlock(&zmq_mutex);
}

static void zmq_publish_discovered(uint32_t lap, uint8_t uap, const char *addr)
{
	char json[192];
	snprintf(json, sizeof(json),
	         "{\"event\":\"discovered\",\"lap\":\"%06X\",\"uap\":\"%02X\",\"addr\":\"%s\"}",
	         lap & 0xFFFFFF, uap, addr);
	zmq_publish(json);
}

static void zmq_publish_name(const char *addr, const char *name)
{
	char esc_name[512];
	char json[768];
	json_escape(name, esc_name, sizeof(esc_name));
	snprintf(json, sizeof(json),
	         "{\"event\":\"name\",\"addr\":\"%s\",\"name\":\"%s\"}",
	         addr, esc_name);
	zmq_publish(json);
}

static void zmq_publish_no_name(const char *addr)
{
	char json[192];
	snprintf(json, sizeof(json),
	         "{\"event\":\"no_name\",\"addr\":\"%s\"}", addr);
	zmq_publish(json);
}

/* ---- "seen" set: UAP:LAP keys we've already dispatched for inquiry
 * this run. Persists for the whole run, independent of the piconet
 * table below (which entries get freed/recreated over time). Only
 * ever touched from the main thread -- no locking needed. */
typedef struct seen_entry {
	char key[16];
	struct seen_entry *next;
} seen_entry_t;

static seen_entry_t *seen_list = NULL;

static int is_seen(const char *key)
{
	for (seen_entry_t *e = seen_list; e; e = e->next)
		if (strcmp(e->key, key) == 0) return 1;
	return 0;
}

static void mark_seen(const char *key)
{
	seen_entry_t *e = malloc(sizeof(*e));
	if (!e) return;
	strncpy(e->key, key, sizeof(e->key) - 1);
	e->key[sizeof(e->key) - 1] = '\0';
	e->next = seen_list;
	seen_list = e;
}

/* ---- packet-type instrumentation: counts every USB packet the
 * firmware hands us, broken down by rx->pkt_type, plus how many
 * BR_PACKETs came back firmware-flagged DISCARD. Answers "is the
 * Ubertooth actually seeing BLE traffic while sweeping for BR/EDR?"
 * (it can -- LE advertisements land in-band during a channel sweep --
 * even though this tool only ever acts on BR_PACKET). Only ever
 * touched from the main thread (same thread that runs cb_scan_track
 * and poll_piconets_and_dispatch), so no locking needed. */
static unsigned long pkt_count_total = 0;
static unsigned long pkt_count_by_type[7] = { 0 }; /* indexed by enum usb_pkt_types */
static unsigned long pkt_count_discarded_br = 0;   /* BR_PACKET with status&DISCARD */

static const char *pkt_type_name(uint8_t t)
{
	switch (t) {
	case BR_PACKET:  return "BR";
	case LE_PACKET:  return "LE";
	case MESSAGE:    return "MESSAGE";
	case KEEP_ALIVE: return "KEEP_ALIVE";
	case SPECAN:     return "SPECAN";
	case LE_PROMISC: return "LE_PROMISC";
	case EGO_PACKET: return "EGO";
	default:         return "UNKNOWN";
	}
}

static void print_pkt_stats(void)
{
	printf("PKTSTATS\ttotal=%lu br=%lu le=%lu le_promisc=%lu message=%lu "
	       "keep_alive=%lu specan=%lu ego=%lu discarded_br=%lu\n",
	       pkt_count_total,
	       pkt_count_by_type[BR_PACKET], pkt_count_by_type[LE_PACKET],
	       pkt_count_by_type[LE_PROMISC], pkt_count_by_type[MESSAGE],
	       pkt_count_by_type[KEEP_ALIVE], pkt_count_by_type[SPECAN],
	       pkt_count_by_type[EGO_PACKET], pkt_count_discarded_br);
	fflush(stdout);

	if (zmq_pub) {
		char json[384];
		snprintf(json, sizeof(json),
		         "{\"event\":\"pkt_stats\",\"total\":%lu,\"br\":%lu,\"le\":%lu,"
		         "\"le_promisc\":%lu,\"message\":%lu,\"keep_alive\":%lu,"
		         "\"specan\":%lu,\"ego\":%lu,\"discarded_br\":%lu}",
		         pkt_count_total,
		         pkt_count_by_type[BR_PACKET], pkt_count_by_type[LE_PACKET],
		         pkt_count_by_type[LE_PROMISC], pkt_count_by_type[MESSAGE],
		         pkt_count_by_type[KEEP_ALIVE], pkt_count_by_type[SPECAN],
		         pkt_count_by_type[EGO_PACKET], pkt_count_discarded_br);
		zmq_publish(json);
	}
}

/* Separate from the UAP:LAP seen-set: "have we EVER resolved a UAP for
 * this LAP this run", used only to silence repeat noise if a LAP goes
 * quiet, gets swept, and later starts transmitting again (a brand new
 * piconet_entry will be created and will have to re-crack the UAP from
 * scratch -- that's expected, not a bug, but we don't need to print
 * intermediate "still cracking" noise for a LAP we already solved). */
static int is_lap_resolved(uint32_t lap)
{
	char key[16];
	snprintf(key, sizeof(key), "L:%06X", lap & 0xFFFFFF);
	return is_seen(key);
}
static void mark_lap_resolved(uint32_t lap)
{
	char key[16];
	snprintf(key, sizeof(key), "L:%06X", lap & 0xFFFFFF);
	mark_seen(key);
}

/* ---- persistent per-LAP piconet table. Only touched from the main
 * thread (both the receive loop and the poll/dispatch function run
 * serially in main()), so no locking needed here either. */
#define PICONET_TABLE_SIZE 256 /* power of 2 */

/* libbtbb packet type values (kept local so this file also builds against
 * older btbb.h versions that do not export the PACKET_TYPE_* names). */
static const char *bb_packet_type_name(uint8_t type)
{
	static const char *names[] = {
		"NULL", "POLL", "FHS", "DM1", "DH1/2-DH1", "HV1",
		"HV2/2-EV3", "HV3/EV3/3-EV3", "DV/3-DH1", "AUX1",
		"DM3/2-DH3", "DH3/3-DH3", "EV4/2-EV5", "EV5/3-EV5",
		"DM5/2-DH5", "DH5/3-DH5"
	};
	return (type < (sizeof(names) / sizeof(names[0]))) ? names[type] : "UNKNOWN";
}

#define BB_MAX_LT_ADDR 8

typedef struct role_stats {
	unsigned long packets;
	long rssi_sum;
	int rssi_min;
	int rssi_max;
	unsigned long cfo_samples;
	long cfo_sum_raw;
	int cfo_min_raw;
	int cfo_max_raw;
	/* Per-role smoothed signal, separate from the shared per-channel
	 * rssi_history[] used in determine_signal_and_noise(). Master and
	 * slave routinely transmit on the SAME hop channel (one channel per
	 * slot pair), so any channel-keyed smoothing window mixes their
	 * readings together -- this EMA is keyed by role instead, so a
	 * strong nearby master packet never leaks into a weak slave's
	 * reported value or vice versa. */
	double rssi_ema;
	int    rssi_ema_init;
} role_stats_t;

static void role_stats_init(role_stats_t *s)
{
    memset(s, 0, sizeof(*s));
}

static void role_stats_add(role_stats_t *s, int rssi)
{
	if (s->packets == 0) {
		s->rssi_min = rssi;
		s->rssi_max = rssi;
	} else {
		if (rssi < s->rssi_min) s->rssi_min = rssi;
		if (rssi > s->rssi_max) s->rssi_max = rssi;
	}
	s->packets++;
	s->rssi_sum += rssi;

	/* Per-role smoothing: plain EMA on this role's own packets only.
	 * alpha=0.3 is a starting point -- lower it for more smoothing,
	 * raise it to track faster movement more responsively. */
	const double alpha = 0.3;
	s->rssi_ema = s->rssi_ema_init ? (alpha * rssi + (1 - alpha) * s->rssi_ema)
	                                : (double)rssi;
	s->rssi_ema_init = 1;
}

static double role_stats_smoothed(const role_stats_t *s)
{
	return s->rssi_ema_init ? s->rssi_ema : 0.0;
}

static void role_stats_add_cfo(role_stats_t *s, int cfo_raw)
{
	if (s->cfo_samples == 0) {
		s->cfo_min_raw = cfo_raw;
		s->cfo_max_raw = cfo_raw;
	} else {
		if (cfo_raw < s->cfo_min_raw) s->cfo_min_raw = cfo_raw;
		if (cfo_raw > s->cfo_max_raw) s->cfo_max_raw = cfo_raw;
	}
	s->cfo_samples++;
	s->cfo_sum_raw += cfo_raw;
}

static double role_stats_avg(const role_stats_t *s)
{
	return s->packets ? (double)s->rssi_sum / (double)s->packets : 0.0;
}

static double role_stats_cfo_khz(const role_stats_t *s)
{
	/* CC2400 FREQEST LSB = 5.2 kHz (see TI CC2400 datasheet). */
	return s->cfo_samples ? ((double)s->cfo_sum_raw / (double)s->cfo_samples) * 5.2 : 0.0;
}

typedef struct piconet_entry {
	uint32_t lap;
	btbb_piconet *pn;
	time_t last_seen;
	role_stats_t master;
	role_stats_t slave[BB_MAX_LT_ADDR];
	unsigned long unknown_role_packets;

	/* Latest per-role CFO sample.  The radar needs a live master/slave
	 * fingerprint, not only the end-of-run averages. */
	int master_cfo_valid;
	int master_cfo_raw;
	int slave_cfo_valid;
	int slave_cfo_raw;
	uint8_t last_slave_lt;

	struct piconet_entry *next;
} piconet_entry_t;

static piconet_entry_t *piconet_table[PICONET_TABLE_SIZE];

static piconet_entry_t *get_or_create_entry(uint32_t lap)
{
	int bucket = lap & (PICONET_TABLE_SIZE - 1);
	for (piconet_entry_t *e = piconet_table[bucket]; e; e = e->next)
		if (e->lap == lap) return e;

	btbb_piconet *pn = btbb_piconet_new();
	if (!pn) return NULL;
	btbb_init_piconet(pn, lap);

	//piconet_entry_t *ne = malloc(sizeof(*ne));
	piconet_entry_t *ne = calloc(1, sizeof(*ne));
	if (!ne) { btbb_piconet_unref(pn); return NULL; }
	ne->lap = lap;
	ne->pn = pn;
	ne->last_seen = time(NULL);
	ne->next = piconet_table[bucket];
	piconet_table[bucket] = ne;
	return ne;
}

static void free_entry(int bucket, piconet_entry_t *target)
{
	piconet_entry_t **pp = &piconet_table[bucket];
	while (*pp) {
		if (*pp == target) {
			*pp = target->next;
			btbb_piconet_unref(target->pn);
			free(target);
			return;
		}
		pp = &(*pp)->next;
	}
}

/* ---- discovery record list: one entry per unique UAP:LAP found this
 * run, kept for the closing summary. Appended by the main thread
 * (poll_piconets_and_dispatch) and updated by the inquiry_worker thread
 * once it knows the outcome (name resolved / skipped / failed) -- the
 * only structure in this file actually touched from both threads, so
 * it gets its own mutex. */
typedef struct discovery_record {
	char addr[19];     /* "??:??:UU:LL:LL:LL" */
	char name[249];
	int has_name;          /* 1 once a name was successfully resolved */
	int inquiry_attempted; /* 1 if we actually tried HCI inquiry */
	struct discovery_record *next;
} discovery_record_t;

static discovery_record_t *discovery_list = NULL;
static discovery_record_t *discovery_tail = NULL;
static pthread_mutex_t discovery_mutex = PTHREAD_MUTEX_INITIALIZER;

static void record_discovery(const char *addr)
{
	discovery_record_t *r = malloc(sizeof(*r));
	if (!r) return;
	strncpy(r->addr, addr, sizeof(r->addr) - 1);
	r->addr[sizeof(r->addr) - 1] = '\0';
	r->name[0] = '\0';
	r->has_name = 0;
	r->inquiry_attempted = 0;
	r->next = NULL;

	pthread_mutex_lock(&discovery_mutex);
	if (discovery_tail) discovery_tail->next = r; else discovery_list = r;
	discovery_tail = r;
	pthread_mutex_unlock(&discovery_mutex);
}

static void record_set_name(const char *addr, const char *name)
{
	pthread_mutex_lock(&discovery_mutex);
	for (discovery_record_t *r = discovery_list; r; r = r->next) {
		if (strcmp(r->addr, addr) == 0) {
			strncpy(r->name, name, sizeof(r->name) - 1);
			r->name[sizeof(r->name) - 1] = '\0';
			r->has_name = 1;
			r->inquiry_attempted = 1;
			break;
		}
	}
	pthread_mutex_unlock(&discovery_mutex);
}

static void record_mark_attempted_no_name(const char *addr)
{
	pthread_mutex_lock(&discovery_mutex);
	for (discovery_record_t *r = discovery_list; r; r = r->next) {
		if (strcmp(r->addr, addr) == 0) {
			r->inquiry_attempted = 1;
			break;
		}
	}
	pthread_mutex_unlock(&discovery_mutex);
}

/* Return the most recently resolved name for a UAP:LAP address. */
static void get_name_for_device(uint32_t lap, uint8_t uap,
                                char *name, size_t name_len)
{
	char addr[19];
	if (!name || name_len == 0) return;
	name[0] = '\0';

	snprintf(addr, sizeof(addr), "??:??:%02X:%02X:%02X:%02X",
	          uap, (lap >> 16) & 0xFF, (lap >> 8) & 0xFF, lap & 0xFF);

	pthread_mutex_lock(&discovery_mutex);
	for (discovery_record_t *r = discovery_list; r; r = r->next) {
		if (strcmp(r->addr, addr) == 0 && r->has_name) {
			strncpy(name, r->name, name_len - 1);
			name[name_len - 1] = '\0';
			break;
		}
	}
	pthread_mutex_unlock(&discovery_mutex);
}

/* Pack libbtbb's decoded baseband payload for the radar's pdu_hex field. */
static size_t packet_payload_hex(btbb_packet *pkt, char *hex, size_t hex_len)
{
	char packed[1024];
	int n;

	if (!hex || hex_len == 0) return 0;
	hex[0] = '\0';

	n = btbb_packet_get_payload_length(pkt);
	if (n <= 0 || n > (int)sizeof(packed) || hex_len < (size_t)n * 2 + 1)
		return 0;

	if (btbb_get_payload_packed(pkt, packed) != n)
		return 0;

	for (int i = 0; i < n; i++)
		snprintf(hex + i * 2, hex_len - i * 2, "%02x",
		         (unsigned char)packed[i]);
	hex[n * 2] = '\0';
	return (size_t)n;
}


static void zmq_publish_packet(piconet_entry_t *e, btbb_packet *pkt,
                               const rx_metrics_t *m, int role_num,
                               double cfo_hz, double cfo_diff_hz,
                               int cfo_diff_valid, const char *name)
{
    char pdu_hex[2048];
    char esc_name[512];
    char json[4096];
    int uap_valid = btbb_piconet_get_flag(e->pn, BTBB_UAP_VALID);
    int rssi_valid = m->rssi_valid;
    int cfo_valid = (m->rx->reserved[1] == 0xA5);
    int crc_ok = btbb_packet_get_flag(pkt, BTBB_CRC_CORRECT);
    uint8_t type = btbb_packet_get_type(pkt);
    uint8_t header_flags = btbb_packet_get_header_flags(pkt);
    size_t pdu_len = 0;

    /* Must actually pack the payload -- this was previously a no-op
     * comment, leaving pdu_hex as an uninitialized 2048-byte stack
     * buffer that got read (and sent over ZMQ) as a C string via %s. */
    pdu_hex[0] = '\0';
    if (btbb_header_present(pkt) &&
        btbb_piconet_get_flag(e->pn, BTBB_CLK6_VALID)) {
        (void)btbb_decode_payload(pkt);
        pdu_len = packet_payload_hex(pkt, pdu_hex, sizeof(pdu_hex));
    }

    json_escape(name ? name : "", esc_name, sizeof(esc_name));

    if (uap_valid) {
        snprintf(json, sizeof(json),
                 "{\"lap\":%u,\"uap\":%u,\"channel\":%u,"
                 "\"pkt_flag\":%u,\"role\":%d,"
                 "\"rssi_dbm\":%.3f,\"snr_db\":%.3f,"   /* <-- now real dBm */
                 "\"cfo_hz\":%.3f,\"cfo_diff_hz\":%.3f,"
                 "\"pdu_len\":%zu,\"pdu_hex\":\"%s\","
                 "\"name\":\"%s\","
                 "\"pkt_type\":%u,\"pkt_type_name\":\"%s\","
                 "\"lt_addr\":%u,\"clk\":%u,\"ac_errors\":%u,"
                 "\"rssi_valid\":%d,\"cfo_valid\":%d,\"crc_ok\":%d}",
                 e->lap & 0xFFFFFF, btbb_piconet_get_uap(e->pn),
                 btbb_packet_get_channel(pkt), header_flags, role_num,
                 rssi_valid ? (double)m->signal_dbm : -100.0,
                 rssi_valid ? (double)m->snr_db : 0.0,   /* optional: real SNR */
                 cfo_hz, cfo_diff_valid ? cfo_diff_hz : 0.0,
                 pdu_len, pdu_hex, name,
                 type, bb_packet_type_name(type), btbb_packet_get_lt_addr(pkt),
                 btbb_packet_get_clkn(pkt), btbb_packet_get_ac_errors(pkt),
                 rssi_valid, cfo_valid, crc_ok);
    } else {
        /* UAP not cracked yet -- this is the common case for a LAP
         * that was *just* heard, and it was previously left as an
         * empty branch (json[4096] never written, then sent via
         * zmq_publish() -> strlen() on uninitialized stack memory).
         * That's what produced non-UTF8 garbage on the wire and
         * crashed app.py's recv_string(). btbb_piconet_get_uap() must
         * not be called here -- it's not meaningful until UAP_VALID. */
        snprintf(json, sizeof(json),
                 "{\"lap\":%u,\"uap\":null,\"channel\":%u,"
                 "\"pkt_flag\":%u,\"role\":%d,"
                 "\"rssi_dbm\":%.3f,\"snr_db\":%.3f,"
                 "\"cfo_hz\":%.3f,\"cfo_diff_hz\":%.3f,"
                 "\"pdu_len\":%zu,\"pdu_hex\":\"%s\","
                 "\"name\":\"%s\","
                 "\"pkt_type\":%u,\"pkt_type_name\":\"%s\","
                 "\"lt_addr\":%u,\"clk\":%u,\"ac_errors\":%u,"
                 "\"rssi_valid\":%d,\"cfo_valid\":%d,\"crc_ok\":%d}",
                 e->lap & 0xFFFFFF,
                 btbb_packet_get_channel(pkt), header_flags, role_num,
                 rssi_valid ? (double)m->signal_dbm : -100.0,
                 rssi_valid ? (double)m->snr_db : 0.0,
                 cfo_hz, cfo_diff_valid ? cfo_diff_hz : 0.0,
                 pdu_len, pdu_hex, esc_name,
                 type, bb_packet_type_name(type), btbb_packet_get_lt_addr(pkt),
                 btbb_packet_get_clkn(pkt), btbb_packet_get_ac_errors(pkt),
                 rssi_valid, cfo_valid, crc_ok);
    }

    zmq_publish(json);
}
#ifdef TOTO
static void zmq_publish_packet(piconet_entry_t *e, btbb_packet *pkt,
                               const usb_pkt_rx *rx, int role_num,
                               double cfo_hz, double cfo_diff_hz,
                               int cfo_diff_valid, const char *name)
{
	char pdu_hex[2048];
	char esc_name[512];
	char json[4096];
	int uap_valid = btbb_piconet_get_flag(e->pn, BTBB_UAP_VALID);
	int rssi_valid = rx->rssi_count != 0;
	int cfo_valid = (rx->reserved[1] == 0xA5);
	int crc_ok = btbb_packet_get_flag(pkt, BTBB_CRC_CORRECT);
	uint8_t type = btbb_packet_get_type(pkt);
	uint8_t header_flags = btbb_packet_get_header_flags(pkt);
	size_t pdu_len = 0;

	if (btbb_header_present(pkt) &&
	    btbb_piconet_get_flag(e->pn, BTBB_CLK6_VALID)) {
		(void)btbb_decode_payload(pkt);
		pdu_len = packet_payload_hex(pkt, pdu_hex, sizeof(pdu_hex));
	} else {
		pdu_hex[0] = '\0';
	}

	json_escape(name ? name : "", esc_name, sizeof(esc_name));

	/* Keep the original radar.js fields and add useful optional fields.
	 * pkt_flag is the Bluetooth FLOW/ARQN/SEQN header flags.
	 * snr_db remains 0 because this path has no calibrated SNR measurement. */
	if (uap_valid) {
		snprintf(json, sizeof(json),
		         "{\"lap\":%u,\"uap\":%u,\"channel\":%u,"
		         "\"pkt_flag\":%u,\"role\":%d,"
		         "\"rssi_dbm\":%.3f,\"snr_db\":0.000,"
		         "\"cfo_hz\":%.3f,\"cfo_diff_hz\":%.3f,"
		         "\"pdu_len\":%zu,\"pdu_hex\":\"%s\","
		         "\"name\":\"%s\","
		         "\"pkt_type\":%u,\"pkt_type_name\":\"%s\","
		         "\"lt_addr\":%u,\"clk\":%u,\"ac_errors\":%u,"
		         "\"rssi_valid\":%d,\"cfo_valid\":%d,\"crc_ok\":%d}",
		         e->lap & 0xFFFFFF, btbb_piconet_get_uap(e->pn),
		         btbb_packet_get_channel(pkt), header_flags, role_num,
		         rssi_valid ? (double)rx->rssi_max : -100.0,
		         cfo_hz, cfo_diff_valid ? cfo_diff_hz : 0.0,
		         pdu_len, pdu_hex, esc_name,
		         type, bb_packet_type_name(type), btbb_packet_get_lt_addr(pkt),
		         btbb_packet_get_clkn(pkt), btbb_packet_get_ac_errors(pkt),
		         rssi_valid, cfo_valid, crc_ok);
	} else {
		snprintf(json, sizeof(json),
		         "{\"lap\":%u,\"uap\":null,\"channel\":%u,"
		         "\"pkt_flag\":%u,\"role\":%d,"
		         "\"rssi_dbm\":%.3f,\"snr_db\":0.000,"
		         "\"cfo_hz\":%.3f,\"cfo_diff_hz\":%.3f,"
		         "\"pdu_len\":%zu,\"pdu_hex\":\"%s\","
		         "\"name\":\"%s\","
		         "\"pkt_type\":%u,\"pkt_type_name\":\"%s\","
		         "\"lt_addr\":%u,\"clk\":%u,\"ac_errors\":%u,"
		         "\"rssi_valid\":%d,\"cfo_valid\":%d,\"crc_ok\":%d}",
		         e->lap & 0xFFFFFF, btbb_packet_get_channel(pkt),
		         header_flags, role_num,
		         rssi_valid ? (double)rx->rssi_max : -100.0,
		         cfo_hz, cfo_diff_valid ? cfo_diff_hz : 0.0,
		         pdu_len, pdu_hex, esc_name,
		         type, bb_packet_type_name(type), btbb_packet_get_lt_addr(pkt),
		         btbb_packet_get_clkn(pkt), btbb_packet_get_ac_errors(pkt),
		         rssi_valid, cfo_valid, crc_ok);
	}

	zmq_publish(json);
}
#endif

static void print_summary(void)
{
	int count = 0;
	printf("SUMMARY_START\n");
	for (discovery_record_t *r = discovery_list; r; r = r->next) {
		const char *status = r->has_name ? "resolved"
		                    : r->inquiry_attempted ? "no_name"
		                    : "not_attempted";
		printf("SUMMARY\t%s\t%s\t%s\n", r->addr, status,
		       r->has_name ? r->name : "");

		if (zmq_pub) {
			char esc_name[512], json[768];
			json_escape(r->has_name ? r->name : "", esc_name, sizeof(esc_name));
			snprintf(json, sizeof(json),
			         "{\"event\":\"summary_entry\",\"addr\":\"%s\",\"status\":\"%s\",\"name\":\"%s\"}",
			         r->addr, status, esc_name);
			zmq_publish(json);
		}
		count++;
	}
	printf("SUMMARY_END\t%d\n", count);
	fflush(stdout);

	if (zmq_pub) {
		char json[64];
		snprintf(json, sizeof(json), "{\"event\":\"summary_end\",\"count\":%d}", count);
		zmq_publish(json);
	}
}

static void free_discovery_list(void)
{
	discovery_record_t *r = discovery_list;
	while (r) {
		discovery_record_t *n = r->next;
		free(r);
		r = n;
	}
	discovery_list = NULL;
	discovery_tail = NULL;
}

/* ---- inquiry job queue: producer = main thread (poll/dispatch),
 * consumer = inquiry_worker thread. */
typedef struct inquiry_job {
	bdaddr_t bdaddr;
	char printable[19];
	struct inquiry_job *next;
} inquiry_job_t;

static inquiry_job_t *queue_head = NULL, *queue_tail = NULL;
static pthread_mutex_t queue_mutex = PTHREAD_MUTEX_INITIALIZER;
static pthread_cond_t queue_cond = PTHREAD_COND_INITIALIZER;
static volatile int worker_stop = 0;

static void queue_push(bdaddr_t *bdaddr, const char *printable)
{
	inquiry_job_t *job = malloc(sizeof(*job));
	if (!job) return;
	bacpy(&job->bdaddr, bdaddr);
	strncpy(job->printable, printable, sizeof(job->printable) - 1);
	job->printable[sizeof(job->printable) - 1] = '\0';
	job->next = NULL;

	pthread_mutex_lock(&queue_mutex);
	if (queue_tail) queue_tail->next = job; else queue_head = job;
	queue_tail = job;
	pthread_cond_signal(&queue_cond);
	pthread_mutex_unlock(&queue_mutex);
}

static inquiry_job_t *queue_pop_blocking(void)
{
	inquiry_job_t *job = NULL;
	pthread_mutex_lock(&queue_mutex);
	while (!queue_head && !worker_stop)
		pthread_cond_wait(&queue_cond, &queue_mutex);
	if (queue_head) {
		job = queue_head;
		queue_head = queue_head->next;
		if (!queue_head) queue_tail = NULL;
	}
	pthread_mutex_unlock(&queue_mutex);
	return job;
}

static void wake_worker_for_shutdown(void)
{
	pthread_mutex_lock(&queue_mutex);
	worker_stop = 1;
	pthread_cond_broadcast(&queue_cond);
	pthread_mutex_unlock(&queue_mutex);
}

/* SIGUSR1: live bypass toggle. `kill -USR1 <pid>`. */
static void toggle_inquiry(int signum)
{
	(void) signum;
	inquiry_enabled = !inquiry_enabled;
	fprintf(stderr, "\n[ubertooth-newscan] inquiry %s\n",
	        inquiry_enabled ? "ENABLED" : "DISABLED (bypass)");
	fflush(stderr);
}

static void usage(void)
{
	printf("ubertooth-newscan - passive Bluetooth piconet discovery with\n");
	printf("live HCI name resolution on new UAP discovery\n");
	printf("\n");
	printf("Options:\n");
	printf("\t-x               enable HCI inquiry/name-resolution on discovery\n");
	printf("\t                 (default: off -- just print addresses passively)\n");
	printf("\t-t <seconds>     total capture time. 0 = run forever. [default: 20]\n");
	printf("\t-r <seconds>     stale-candidate timeout: forget an unresolved LAP\n");
	printf("\t                 if it's produced no packets for this long. 0 =\n");
	printf("\t                 never forget. [default: 30]\n");
	printf("\t-d <seconds>     poll interval to check for newly-resolved UAPs\n");
	printf("\t                 while sniffing. [default: 2]\n");
	printf("\t-e <0-4>         max_ac_errors [default: %d]\n", max_ac_errors);
	printf("\t-b <hciX>        local Bluetooth device to use for inquiry [hci0]\n");
	printf("\t-U <0-7>         Ubertooth device to use\n");
	printf("\t-Z <endpoint>    publish live packet JSON plus discovery/name/summary\n");
	printf("\t-q <file.pcap>    capture decoded BR/EDR packets to PCAP\n");
	printf("\t                 (same libbtbb format as ubertooth-rx -q)\n");
	printf("\t                 events on a ZMQ PUB socket bound to <endpoint>, e.g.\n");
	printf("\t                 -Z tcp://*:5555 . Off by default.\n");
	printf("\n");
	printf("Notes:\n");
	printf("\tExtended per-device info (LMP version, features, manufacturer,\n");
	printf("\tAFH map) needs an ACL connection, which needs root or\n");
	printf("\tcap_net_raw+cap_net_admin. Without it, that part is skipped and\n");
	printf("\ta one-line notice is printed; name resolution always works.\n");
	printf("\tPKTSTATS lines (on the -d cadence, and once at exit) report\n");
	printf("\thow many packets of each type (BR/LE/LE_PROMISC/MESSAGE/\n");
	printf("\tKEEP_ALIVE/SPECAN/EGO) the firmware has sent; PKTTYPE_SEEN\n");
	printf("\tfires once the first time a non-BR type (e.g. LE) shows up.\n");
	printf("\n");
	printf("Runtime control:\n");
	printf("\tSIGUSR1 (kill -USR1 <pid>) toggles inquiry on/off live.\n");
}

/* ------------------------------------------------------------------ */
/* HCI name / extended info resolution (unchanged from ubertooth-scan) */
/* ------------------------------------------------------------------ */

static void extra_info(int dd, int dev_id, bdaddr_t *bdaddr)
{
	uint16_t handle, offset;
	uint8_t features[8], max_page = 0;
	char name[249], *tmp;
	char addr[19] = { 0 };
	uint8_t mode, afh_map[10];
	struct hci_version version;
	struct hci_dev_info di;
	struct hci_conn_info_req *cr;
	int i, cc = 0;

	if (hci_devinfo(dev_id, &di) < 0) {
		perror("Can't get device info");
		return;
	}

	cr = malloc(sizeof(*cr) + sizeof(struct hci_conn_info));
	if (!cr) {
		perror("Can't allocate connection info");
		return;
	}

	bacpy(&cr->bdaddr, bdaddr);
	cr->type = ACL_LINK;
	if (ioctl(dd, HCIGETCONNINFO, (unsigned long) cr) < 0) {
		if (hci_create_connection(dd, bdaddr,
					htobs(di.pkt_type & ACL_PTYPE_MASK),
					0, 0x01, &handle, 25000) < 0) {
			/* Opening an ACL link needs root or
			 * CAP_NET_RAW+CAP_NET_ADMIN. Without it this always
			 * fails with EPERM/EACCES -- that's expected when
			 * not running privileged, not an error worth
			 * repeating per device. Name resolution above
			 * doesn't need a connection, so it still works;
			 * we just can't fetch LMP version/features/manufacturer/
			 * AFH map without one. Explain once, then stay quiet. */
			static int warned_no_perm = 0;
			if (errno == EPERM || errno == EACCES) {
				if (!warned_no_perm) {
					warned_no_perm = 1;
					fprintf(stderr,
					        "[ubertooth-newscan] no permission to open ACL connections "
					        "(need root or cap_net_raw+cap_net_admin) -- extended info "
					        "(LMP version/features/manufacturer/AFH map) will be skipped "
					        "from here on; names still resolve fine.\n");
				}
			} else {
				perror("Can't create connection");
			}
			free(cr);
			return;
		}
		sleep(1);
		cc = 1;
	} else
		handle = htobs(cr->conn_info->handle);

	ba2str(bdaddr, addr);
	printf("\tBD Address:  %s\n", addr);

	if (hci_read_remote_name(dd, bdaddr, sizeof(name), name, 25000) == 0)
		printf("\tDevice Name: %s\n", name);

	if (hci_read_remote_version(dd, handle, &version, 20000) == 0) {
		char *ver = lmp_vertostr(version.lmp_ver);
		printf("\tLMP Version: %s (0x%x) LMP Subversion: 0x%x\n"
			"\tManufacturer: %s (%d)\n",
			ver ? ver : "n/a",
			version.lmp_ver,
			version.lmp_subver,
			bt_compidtostr(version.manufacturer),
			version.manufacturer);
		if (ver) bt_free(ver);
	}

	memset(features, 0, sizeof(features));
	hci_read_remote_features(dd, handle, features, 20000);

	if ((di.features[7] & LMP_EXT_FEAT) && (features[7] & LMP_EXT_FEAT))
		hci_read_remote_ext_features(dd, handle, 0, &max_page,
							features, 20000);

	printf("\tFeatures%s: 0x%2.2x 0x%2.2x 0x%2.2x 0x%2.2x "
				"0x%2.2x 0x%2.2x 0x%2.2x 0x%2.2x\n",
		(max_page > 0) ? " page 0" : "",
		features[0], features[1], features[2], features[3],
		features[4], features[5], features[6], features[7]);

	tmp = lmp_featurestostr(features, "\t\t", 63);
	if (tmp) { printf("%s\n", tmp); bt_free(tmp); }

	for (i = 1; i <= max_page; i++) {
		if (hci_read_remote_ext_features(dd, handle, i, NULL,
							features, 20000) < 0)
			continue;
		printf("\tFeatures page %d: 0x%2.2x 0x%2.2x 0x%2.2x 0x%2.2x "
					"0x%2.2x 0x%2.2x 0x%2.2x 0x%2.2x\n", i,
			features[0], features[1], features[2], features[3],
			features[4], features[5], features[6], features[7]);
	}

	if (hci_read_clock_offset(dd, handle, &offset, 1000) == 0)
		printf("\tClock offset: 0x%4.4x\n", btohs(offset));

	if (hci_read_afh_map(dd, handle, &mode, afh_map, 1000) == 0 && mode == 0x01) {
		printf("\tAFH Map: 0x");
		for (i = 0; i < 10; i++) printf("%02x", afh_map[i]);
		printf("\n");
	}

	free(cr);

	if (cc) {
		usleep(10000);
		hci_disconnect(dd, handle, HCI_OE_USER_ENDED_CONNECTION, 10000);
	}
}

static void print_name_and_class(int dev_handle, int dev_id, bdaddr_t *bdaddr,
                                  const char *printable_addr)
{
	char name[248] = { 0 };
	int got_name = hci_read_remote_name(dev_handle, bdaddr, sizeof(name), name, 0) == 0;
	if (!got_name)
		strcpy(name, "[unknown]");

	printf("INQUIRY_DONE\t%s\t%s\n", printable_addr, name);
	fflush(stdout);

	if (got_name) {
		record_set_name(printable_addr, name);
		zmq_publish_name(printable_addr, name);
	} else {
		record_mark_attempted_no_name(printable_addr);
		zmq_publish_no_name(printable_addr);
	}

	extra_info(dev_handle, dev_id, bdaddr);
}

/* ------------------------------------------------------------------ */
/* Background worker: pops addresses off the queue, does the blocking  */
/* HCI work, off the USB/btbb thread.                                  */
/* ------------------------------------------------------------------ */

static void *inquiry_worker(void *arg)
{
	(void) arg;
	for (;;) {
		inquiry_job_t *job = queue_pop_blocking();
		if (!job) {
			if (worker_stop) break;
			continue;
		}

		if (inquiry_enabled) {
			printf("INQUIRY_START\t%s\n", job->printable);
			fflush(stdout);
			print_name_and_class(g_dev_handle, g_dev_id, &job->bdaddr,
			                     job->printable);
		} else {
			printf("INQUIRY_SKIPPED\t%s\n", job->printable);
			fflush(stdout);
		}
		free(job);
	}
	return NULL;
}

static uint64_t capture_timestamp_ns(void)
{
	struct timespec ts;
	if (clock_gettime(CLOCK_REALTIME, &ts) != 0)
		return 0;
	return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static void pcap_capture_packet(piconet_entry_t *e, btbb_packet *pkt,
                                const rx_metrics_t *m)
{
	uint8_t uap = 0;
	uint32_t lap = e->lap & 0xFFFFFF;
	uint64_t ns;
	int rc;

	if (!pcap_handle)
		return;

	/* The PCAP pseudo-header can carry the recovered UAP.  Until UAP
	 * cracking succeeds, leave it unknown (0). */
	if (btbb_piconet_get_flag(e->pn, BTBB_UAP_VALID))
		uap = btbb_piconet_get_uap(e->pn);

	ns = capture_timestamp_ns();
	rc = btbb_pcap_append_packet(pcap_handle, ns,
	                              m->signal_dbm, m->noise_dbm,
	                              lap, uap, pkt);
	if (rc < 0) {
		fprintf(stderr, "[ubertooth-newscan] PCAP write failed (rc=%d)\n", rc);
		/* Avoid flooding stderr if the filesystem/pipe is broken. */
		btbb_pcap_close(pcap_handle);
		pcap_handle = NULL;
	}
}

static void analyze_br_packet(piconet_entry_t *e, btbb_packet *pkt,
                              const rx_metrics_t *m)
{
    uint8_t type = btbb_packet_get_type(pkt);
    uint8_t lt = btbb_packet_get_lt_addr(pkt);
    const char *role = "UNKNOWN";
    int role_num = 0;
    int rssi_valid = m->rssi_valid;
    int rssi = (int)m->signal_dbm;          /* <-- corrected dBm */
    int cfo_valid = (m->rx->reserved[1] == 0xA5);
    int cfo_raw = (int)(int8_t)m->rx->reserved[0];
    double cfo_hz = cfo_valid ? (double)cfo_raw * 5200.0 : 0.0;
    double cfo_diff_hz = 0.0;
    int cfo_diff_valid = 0;
    char name[249];

    if (btbb_piconet_get_flag(e->pn, BTBB_CLK6_VALID)) {
		uint32_t master_clk1 =
			(btbb_packet_get_clkn(pkt) +
			 (uint32_t)btbb_piconet_get_clk_offset(e->pn)) & 0x3fffffff;
		//if ((master_clk1 & 2) == 0) {
		if ((master_clk1 & 1) == 0) {
			role = "MASTER";
			role_num = 1;
		} else {
			role = "SLAVE";
			role_num = 2;
		}
	}

    if (rssi_valid) {
        if (role_num == 1)
            role_stats_add(&e->master, rssi);
        else if (role_num == 2 && lt < BB_MAX_LT_ADDR)
            role_stats_add(&e->slave[lt], rssi);
        else
            e->unknown_role_packets++;
    }

    if (cfo_valid) {
		if (role_num == 1) {
			role_stats_add_cfo(&e->master, cfo_raw);
			e->master_cfo_valid = 1;
			e->master_cfo_raw = cfo_raw;
		} else if (role_num == 2 && lt < BB_MAX_LT_ADDR) {
			role_stats_add_cfo(&e->slave[lt], cfo_raw);
			e->slave_cfo_valid = 1;
			e->slave_cfo_raw = cfo_raw;
			e->last_slave_lt = lt;
		}
	}

	if (e->master_cfo_valid && e->slave_cfo_valid) {
		cfo_diff_hz = ((double)e->master_cfo_raw -
		               (double)e->slave_cfo_raw) * 5200.0;
		cfo_diff_valid = 1;
	}

    if (btbb_piconet_get_flag(e->pn, BTBB_UAP_VALID))
        get_name_for_device(e->lap, btbb_piconet_get_uap(e->pn),
                            name, sizeof(name));
    else
        name[0] = '\0';
	printf("name :%s\n",name);
    printf("PKT\tLAP=%06X\ttype=%s\tlt=%u\trole=%s\tch=%u\tclk=%08X\t",
           e->lap & 0xFFFFFF, bb_packet_type_name(type), lt, role,
           btbb_packet_get_channel(pkt), btbb_packet_get_clkn(pkt));
    if (rssi_valid) printf("rssi=%d", rssi); else printf("rssi=n/a");
    if (cfo_valid) printf("\tcfo=%.1f_kHz", cfo_hz / 1000.0); else printf("\tcfo=n/a");
    if (cfo_diff_valid) printf("\tdcfo=%.1f_kHz", cfo_diff_hz / 1000.0);
    printf("\n");

    if (zmq_pub)
        zmq_publish_packet(e, pkt, m, role_num, cfo_hz,
                           cfo_diff_hz, cfo_diff_valid, name);

    if (lt == 0)
		printf("PKTCLASS\tLAP=%06X\t%s\tBROADCAST_LT_ADDR\n",
		       e->lap & 0xFFFFFF, bb_packet_type_name(type));
}
#ifdef TOTO

static void analyze_br_packet(piconet_entry_t *e, btbb_packet *pkt,
                              const usb_pkt_rx *rx)
{
	uint8_t type = btbb_packet_get_type(pkt);
	uint8_t lt = btbb_packet_get_lt_addr(pkt);
	const char *role = "UNKNOWN";
	int role_num = 0;
	int rssi_valid = rx->rssi_count != 0;
	//int rssi = (int)rx->rssi_avg;
	int rssi = (int)rx->rssi_max;
	int cfo_valid = (rx->reserved[1] == 0xA5);
	int cfo_raw = (int)(int8_t)rx->reserved[0];
	double cfo_hz = cfo_valid ? (double)cfo_raw * 5200.0 : 0.0;
	double cfo_diff_hz = 0.0;
	int cfo_diff_valid = 0;
	char name[249];

	if (btbb_piconet_get_flag(e->pn, BTBB_CLK6_VALID)) {
		uint32_t master_clk1 =
			(btbb_packet_get_clkn(pkt) +
			 (uint32_t)btbb_piconet_get_clk_offset(e->pn)) & 0x3fffffff;
		if ((master_clk1 & 1) == 0) {
			role = "MASTER";
			role_num = 1;
		} else {
			role = "SLAVE";
			role_num = 2;
		}
	}

	if (rssi_valid) {
		if (role_num == 1)
			role_stats_add(&e->master, rssi);
		else if (role_num == 2 && lt < BB_MAX_LT_ADDR)
			role_stats_add(&e->slave[lt], rssi);
		else
			e->unknown_role_packets++;
	}

	if (cfo_valid) {
		if (role_num == 1) {
			role_stats_add_cfo(&e->master, cfo_raw);
			e->master_cfo_valid = 1;
			e->master_cfo_raw = cfo_raw;
		} else if (role_num == 2 && lt < BB_MAX_LT_ADDR) {
			role_stats_add_cfo(&e->slave[lt], cfo_raw);
			e->slave_cfo_valid = 1;
			e->slave_cfo_raw = cfo_raw;
			e->last_slave_lt = lt;
		}
	}

	if (e->master_cfo_valid && e->slave_cfo_valid) {
		cfo_diff_hz = ((double)e->master_cfo_raw -
		               (double)e->slave_cfo_raw) * 5200.0;
		cfo_diff_valid = 1;
	}

	if (btbb_piconet_get_flag(e->pn, BTBB_UAP_VALID))
		get_name_for_device(e->lap, btbb_piconet_get_uap(e->pn),
		                    name, sizeof(name));
	else
		name[0] = '\0';

	printf("PKT\tLAP=%06X\ttype=%s\tlt=%u\trole=%s\tch=%u\tclk=%08X\t",
	       e->lap & 0xFFFFFF, bb_packet_type_name(type), lt, role,
	       btbb_packet_get_channel(pkt), btbb_packet_get_clkn(pkt));
	if (rssi_valid) printf("rssi=%d", rssi); else printf("rssi=n/a");
	if (cfo_valid) printf("\tcfo=%.1f_kHz", cfo_hz / 1000.0); else printf("\tcfo=n/a");
	if (cfo_diff_valid) printf("\tdcfo=%.1f_kHz", cfo_diff_hz / 1000.0);
	printf("\n");

	if (zmq_pub)
		zmq_publish_packet(e, pkt, rx, role_num, cfo_hz,
		                   cfo_diff_hz, cfo_diff_valid, name);

	if (lt == 0)
		printf("PKTCLASS\tLAP=%06X\t%s\tBROADCAST_LT_ADDR\n",
		       e->lap & 0xFFFFFF, bb_packet_type_name(type));
}
#endif
static void print_role_summary(const piconet_entry_t *e)
{
	if (e->master.packets)
		printf("ROLESTAT\tLAP=%06X\tMASTER\tpackets=%lu\trssi_avg=%.1f\trssi_smoothed=%.1f\trssi_min=%d\trssi_max=%d\tcfo_avg_kHz=%.1f\tcfo_samples=%lu\n",
		       e->lap & 0xFFFFFF, e->master.packets, role_stats_avg(&e->master),
		       role_stats_smoothed(&e->master),
		       e->master.rssi_min, e->master.rssi_max, role_stats_cfo_khz(&e->master),
		       e->master.cfo_samples);
	for (int lt = 1; lt < BB_MAX_LT_ADDR; lt++) {
		const role_stats_t *s = &e->slave[lt];
		if (s->packets)
			printf("ROLESTAT\tLAP=%06X\tSLAVE_LT=%d\tpackets=%lu\trssi_avg=%.1f\trssi_smoothed=%.1f\trssi_min=%d\trssi_max=%d\tcfo_avg_kHz=%.1f\tcfo_samples=%lu\n",
			       e->lap & 0xFFFFFF, lt, s->packets, role_stats_avg(s),
			       role_stats_smoothed(s),
			       s->rssi_min, s->rssi_max, role_stats_cfo_khz(s), s->cfo_samples);
	}
}

/* ------------------------------------------------------------------ */
/* Packet callback: finds any access code, looks up (or creates) OUR   */
/* OWN persistent piconet object for that LAP, and feeds the packet    */
/* into it directly. Never touches libbtbb's internal survey table.    */
/* ------------------------------------------------------------------ */

static void cb_scan_track(ubertooth_t *ut, void *args)
{
	(void) args;
	btbb_packet *pkt = NULL;
	int offset;
	uint32_t clkn, lap;

	usb_pkt_rx usbpkt = fifo_pop(ut->fifo);
	usb_pkt_rx *rx = &usbpkt;
	char syms[BANK_LEN * 10] = { 0 };
	ubertooth_unpack_symbols((uint8_t *) rx->data, syms);

	/* Instrumentation: count every packet the firmware hands us, by
	 * type, before we filter anything out below. Answers "is the
	 * Ubertooth actually seeing BLE traffic while sweeping BR/EDR?" */
	pkt_count_total++;
	if (rx->pkt_type < 7) pkt_count_by_type[rx->pkt_type]++;
	if (rx->pkt_type == BR_PACKET && (rx->status & DISCARD))
		pkt_count_discarded_br++;
	if (rx->pkt_type != BR_PACKET) {
		static int type_seen[7] = { 0 };
		if (rx->pkt_type < 7 && !type_seen[rx->pkt_type]) {
			type_seen[rx->pkt_type] = 1;
			printf("PKTTYPE_SEEN\t%s\tch=%d\n",
			       pkt_type_name(rx->pkt_type), rx->channel);
			fflush(stdout);
		}
	}

	/* Same gatekeeping as libubertooth's cb_rx() -- the callback that
	 * `ubertooth-rx -z` actually drives survey mode with. Skip:
	 *  - anything that isn't a BR/EDR packet (e.g. BLE advertisements
	 *    picked up while sweeping), and
	 *  - BR/EDR packets the firmware itself already flagged unreliable
	 *    (a hop landed mid-packet, etc).
	 * Neither of these was being filtered before, so garbage bits were
	 * reaching btbb_find_ac()/btbb_process_packet() and skewing UAP
	 * cracking's CRC/HEC voting -- the direct cause of wrong UAPs
	 * winning before the correct one did. */
	if (rx->pkt_type != BR_PACKET)
		goto out;
	if (rx->status & DISCARD)
		goto out;

	if (rx->channel > (NUM_BREDR_CHANNELS - 1))
		goto out;

	/* Only compute/update the per-channel history-based signal & noise
	 * estimate for packets that survive gatekeeping above -- this must
	 * come after the channel-range check, since determine_signal_and_noise()
	 * indexes rssi_history[NUM_BREDR_CHANNELS][...] by rx->channel with no
	 * bounds check of its own. Calling it earlier (on LE/MESSAGE/KEEP_ALIVE/
	 * SPECAN/EGO packets or any packet with an out-of-range channel) is an
	 * out-of-bounds array access -- undefined behaviour that can corrupt
	 * unrelated global state and is a likely contributor to the erratic
	 * RSSI readings you're seeing. */
	int8_t signal_level;
	int8_t noise_level;
	determine_signal_and_noise( rx, &signal_level, &noise_level );
	rx_metrics_t metrics = {
		.rx = rx,
		.signal_dbm = signal_level,
		.noise_dbm = noise_level,
		.snr_db = (int8_t)(signal_level - noise_level),
		.rssi_valid = rx->rssi_count != 0
	};

	offset = btbb_find_ac(syms, BANK_LEN, LAP_ANY, max_ac_errors, &pkt);
	if (offset < 0)
		goto out;

	/* Tell libbtbb what it's looking at before handing over the data --
	 * cb_rx() does this too. Without it, header/payload demodulation
	 * (which UAP cracking's HEC/CRC checks depend on) can't be trusted. */
	btbb_packet_set_modulation(pkt, BTBB_MOD_GFSK);
	btbb_packet_set_transport(pkt, BTBB_TRANSPORT_ANY);

	clkn = (rx->clkn_high << 20) + (le32toh(rx->clk100ns) + offset * 10) / 3125;
	btbb_packet_set_data(pkt, syms + offset, BANK_LEN * 10 - offset,
	                      rx->channel, clkn);

	lap = btbb_packet_get_lap(pkt);

	printf("RAW\tch=%2d\tLAP=%06x\terr=%u\t rssi=%d\n",
	       btbb_packet_get_channel(pkt), lap, btbb_packet_get_ac_errors(pkt), signal_level);

	piconet_entry_t *e = get_or_create_entry(lap);
	if (!e) goto out;
	e->last_seen = time(NULL);

	/* Update OUR object directly -- this is the same call libbtbb's own
	 * cb_rx makes when following a known LAP; the only difference here
	 * is that we auto-create one such object per newly-heard LAP. */
	btbb_process_packet(pkt, e->pn);

if (btbb_packet_get_type(pkt) == 2) {
    int len = btbb_packet_get_payload_length(pkt);

    printf("FHS_DECODED\tpayload_len=%d\n", len);

    if (len > 0) {
        char payload[256];

        int n = btbb_get_payload_packed(pkt, payload);

        printf("FHS_PAYLOAD\t");
        for (int i = 0; i < n; i++)
            printf("%02X", (unsigned char)payload[i]);
        printf("\n");
    }
}

	/* Store the same decoded BR/EDR packet representation used by
	 * ubertooth-rx -q.  Do this after btbb_process_packet(), so any UAP,
	 * header, CRC/HEC and payload information recovered from this packet is
	 * available to libbtbb's PCAP writer. */
	pcap_capture_packet(e, pkt, &metrics);

	/* btbb_process_packet() may recover UAP/CLK/header. Publish immediately
	 * after this pass: LAP is already known, while UAP/role/CFO/PDU/name are
	 * included whenever they are available. This keeps ZMQ latency at one
	 * received USB packet instead of waiting for the periodic drain. */
	//analyze_br_packet(e, pkt, rx);
	analyze_br_packet(e, pkt, &metrics);


	out:
	if (pkt) btbb_packet_unref(pkt);
}

/* ------------------------------------------------------------------ */
/* Poll our persistent table for newly-resolved UAPs, dispatch them,   */
/* and reclaim memory for entries we no longer need to track.          */
/* ------------------------------------------------------------------ */

static void poll_piconets_and_dispatch(const char *local_key, int stale_timeout)
{
	time_t now = time(NULL);

	for (int b = 0; b < PICONET_TABLE_SIZE; b++) {
		piconet_entry_t *e = piconet_table[b];
		while (e) {
			piconet_entry_t *next = e->next; /* e may be freed below */

			if (btbb_piconet_get_flag(e->pn, BTBB_UAP_VALID)) {
				uint8_t uap = btbb_piconet_get_uap(e->pn);
				uint32_t lap = e->lap;
				char key[16], addr[19];

				snprintf(key, sizeof(key), "%02X:%06X", uap, lap & 0xFFFFFF);
				snprintf(addr, sizeof(addr), "??:??:%02X:%02X:%02X:%02X", uap,
				         (lap >> 16) & 0xFF, (lap >> 8) & 0xFF, lap & 0xFF);

				if (local_key && strcmp(key, local_key) == 0) {
					if (!is_seen(key)) {
						mark_seen(key);
						printf("BLACKLISTED\t%s\t(local hci0)\n", addr);
						fflush(stdout);
					}
					/* Keep resolved piconets alive: their clock/UAP state is useful for
					 * classifying subsequent packets and accumulating RSSI by role. */
				} else if (is_seen(key)) {
					/* Already dispatched, but KEEP the piconet entry. We need its
					 * clock/UAP state to classify subsequent packets. */
				} else {
					mark_seen(key);
					mark_lap_resolved(lap);
					printf("DISCOVERED\t%s\n", addr);
					fflush(stdout);
					record_discovery(addr);
					zmq_publish_discovered(lap, uap, addr);

					char full_addr[19];
					bdaddr_t bdaddr;
					snprintf(full_addr, sizeof(full_addr),
					         "00:00:%02X:%02X:%02X:%02X", uap,
					         (lap >> 16) & 0xFF, (lap >> 8) & 0xFF, lap & 0xFF);
					str2ba(full_addr, &bdaddr);
					queue_push(&bdaddr, addr);

					/* Keep the entry for continued role/RSSI analysis. */
				}
			} else if (stale_timeout > 0 && (now - e->last_seen) >= stale_timeout) {
				/* No traffic for a while, UAP never cracked --
				 * most likely an AC-error false positive. Free it
				 * to bound memory. A LAP that's still genuinely
				 * transmitting is untouched here, no matter how
				 * long cracking takes or how many others are also
				 * in-flight. */
				print_role_summary(e);
				printf("STALE\t??:??:??:%02X:%02X:%02X\n",
				       (e->lap >> 16) & 0xFF, (e->lap >> 8) & 0xFF, e->lap & 0xFF);
				fflush(stdout);
				free_entry(b, e);
			}
			/* else: still live and still cracking -- leave alone */

			e = next;
		}
	}
}

/* ------------------------------------------------------------------ */

int main(int argc, char *argv[])
{
	int r, rv, opt, dev_id, dev_handle;
	int timeout = 20;
	int stale_timeout = 30;
	int drain_interval = 2;
	uint8_t extended = 0;
	int ubertooth_device = -1;
	char *bt_dev = "hci0";
	char *zmq_endpoint = NULL;
	char *pcap_filename = NULL;
	ubertooth_t *ut = NULL;

	while ((opt = getopt(argc, argv, "hU:t:r:d:e:xb:Z:q:")) != EOF) {
		switch (opt) {
		case 'U': ubertooth_device = atoi(optarg); break;
		case 'b': bt_dev = optarg; break;
		case 't': timeout = atoi(optarg); break;
		case 'r': stale_timeout = atoi(optarg); break;
		case 'd': drain_interval = atoi(optarg); break;
		case 'e': max_ac_errors = atoi(optarg); break;
		case 'x': extended = 1; break;
		case 'Z': zmq_endpoint = optarg; break;
		case 'q': pcap_filename = optarg; break;
		case 'h':
		default:
			usage();
			return 1;
		}
	}
	if (drain_interval < 1) drain_interval = 1;

	if (zmq_endpoint) {
		zmq_ctx = zmq_ctx_new();
		if (!zmq_ctx) {
			perror("zmq_ctx_new");
			return 1;
		}
		zmq_pub = zmq_socket(zmq_ctx, ZMQ_PUB);
		if (!zmq_pub) {
			perror("zmq_socket");
			return 1;
		}
		if (zmq_bind(zmq_pub, zmq_endpoint) != 0) {
			perror("zmq_bind");
			return 1;
		}
		fprintf(stderr, "[ubertooth-newscan] publishing events on ZMQ PUB %s\n",
		        zmq_endpoint);
	}

	/* Line-buffer stdout so a controlling process sees events live. */
	setvbuf(stdout, NULL, _IOLBF, 0);

	inquiry_enabled = extended;

	dev_id = hci_devid(bt_dev);
	if (dev_id < 0) {
		printf("error: Unable to find %s (%d)\n", bt_dev, dev_id);
		return 1;
	}

	dev_handle = hci_open_dev(dev_id);
	if (dev_handle < 0) {
		perror("HCI device open failed");
		return 1;
	}
	g_dev_handle = dev_handle;
	g_dev_id = dev_id;

	/* Build the blacklist key for our own adapter. */
	char local_key[16] = { 0 };
	struct hci_dev_info di;
	if (hci_devinfo(dev_id, &di) == 0) {
		uint8_t *b = di.bdaddr.b; /* b[0] = LSB (verify against your BlueZ) */
		uint8_t local_uap = b[3];
		int local_lap = (b[2] << 16) | (b[1] << 8) | b[0];
		snprintf(local_key, sizeof(local_key), "%02X:%06X", local_uap,
		         local_lap & 0xFFFFFF);
		char printable[19];
		ba2str(&di.bdaddr, printable);
		fprintf(stderr, "[ubertooth-newscan] local %s = %s (blacklisted key %s)\n",
		        bt_dev, printable, local_key);
	} else {
		perror("Can't read local device info (blacklist disabled)");
	}

	ut = ubertooth_start(ubertooth_device);
	if (ut == NULL) {
		usage();
		return 1;
	}
	rv = ubertooth_check_api(ut);
	if (rv < 0) return 1;

	cmd_set_channel(ut->devh, 9999); /* sweep mode */
	register_cleanup_handler(ut, 0);

	struct sigaction sa;
	memset(&sa, 0, sizeof(sa));
	sa.sa_handler = toggle_inquiry;
	sigaction(SIGUSR1, &sa, NULL);

	/* NOTE: no btbb_init_survey() here -- we don't use libbtbb's
	 * internal survey table at all in this version. */
	btbb_init(max_ac_errors);

	if (pcap_filename) {
		int pcap_rc = btbb_pcap_create_file(pcap_filename, &pcap_handle);
		if (pcap_rc < 0 || !pcap_handle) {
			fprintf(stderr, "[ubertooth-newscan] cannot create PCAP '%s' (rc=%d)\n",
			        pcap_filename, pcap_rc);
			pcap_handle = NULL;
			return 1;
		}
		fprintf(stderr, "[ubertooth-newscan] capturing BR/EDR packets to %s\n",
		        pcap_filename);
	}

	if (timeout) ubertooth_set_timeout(ut, timeout);

	r = ubertooth_bulk_init(ut);
	if (r < 0) return r;

	r = ubertooth_bulk_thread_start();
	if (r < 0) return r;

	r = cmd_rx_syms(ut->devh);
	if (r < 0) return r;

	pthread_t worker_tid;
	worker_stop = 0;
	if (pthread_create(&worker_tid, NULL, inquiry_worker, NULL) != 0) {
		perror("Can't start inquiry worker thread");
		return 1;
	}

	printf("PID\t%d\n", getpid());
	printf("MODE\tpassive-persistent-track (inquiry %s)\n",
	       inquiry_enabled ? "on" : "off");
	fflush(stdout);

	time_t last_drain = time(NULL);

	while (!ut->stop_ubertooth) {
		ubertooth_bulk_receive(ut, cb_scan_track, NULL);

		time_t now = time(NULL);
		if (now - last_drain >= drain_interval) {
			poll_piconets_and_dispatch(local_key[0] ? local_key : NULL,
			                            stale_timeout);
			//print_pkt_stats();
			last_drain = now;
		}
	}

	/* Final pass for anything resolved right at the edge of timeout. */
	poll_piconets_and_dispatch(local_key[0] ? local_key : NULL, stale_timeout);

	ubertooth_bulk_thread_stop();
	ubertooth_stop(ut);

	wake_worker_for_shutdown();
	pthread_join(worker_tid, NULL);

	if (pcap_handle) {
		btbb_pcap_close(pcap_handle);
		pcap_handle = NULL;
	}

	/* Worker thread has joined -- no more concurrent writers to the
	 * discovery list, safe to print/publish and free it. Wrap-up:
	 * every LAP/UAP found this run, and the name if one was resolved. */
	print_pkt_stats();
	print_summary();
	free_discovery_list();

	/* Free anything left in the piconet table (unresolved at exit). */
	for (int b = 0; b < PICONET_TABLE_SIZE; b++) {
		piconet_entry_t *e = piconet_table[b];
		while (e) {
			piconet_entry_t *next = e->next;
			print_role_summary(e);
			btbb_piconet_unref(e->pn);
			free(e);
			e = next;
		}
		piconet_table[b] = NULL;
	}

	seen_entry_t *se = seen_list;
	while (se) { seen_entry_t *n = se->next; free(se); se = n; }

	if (zmq_pub) zmq_close(zmq_pub);
	if (zmq_ctx) zmq_ctx_destroy(zmq_ctx);

	close(dev_handle);
	return 0;
}