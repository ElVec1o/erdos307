#!/bin/bash
# launch.sh [N] : THE one command for branch191.  Builds, builds stage 0 if missing, sets the LIVE parameter files (state defaults; edit them while running):
#   q/NICE 10   q/CLASSMAX_mitm 3  q/CLASSMAX_band 5  q/CLASSMAX_synj 4  q/CLASSMAX_gp 6  q/CLASSMAX_sieve 2  q/THREADS_mitm 2
# (RAM: one mitm_tail process = about 2.2 GB + 0.1 GB per thread; synj2 rss cap 6 GB per process via SYNJ_RSS_GB; guard_rss.sh kills any engine above 10 GB; the queue retries a unit twice, then q/ALARM.)
# then starts the checkpointed queue with N workers (default 6; the plan assumes 6 effective lanes while other jobs share the machine, 9 when quiet).
# DO NOT run this before READY.md says so.   Control: ./qctl.sh status | pause | resume | stop | kill | workers N | clear-alarm ; ./qlist.sh prints the unit list with estimated core-h.
cd "$(dirname "$0")"; . ./hconf.sh || exit 1
[ -s stage0/COUNT ] || ./stage0.sh || exit 1
mkdir -p q
dflt(){ [ -e q/$1 ] || echo $2 > q/$1; }
dflt NICE 10; dflt CLASSMAX_mitm 3; dflt CLASSMAX_band 5; dflt CLASSMAX_synj 4; dflt CLASSMAX_gp 6; dflt CLASSMAX_sieve 2; dflt THREADS_mitm 2
exec ./qctl.sh start ${1:-6}
