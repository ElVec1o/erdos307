#!/bin/bash
# launch.sh [N] : THE one command.  Builds, builds the stage-0 input of H.conf if missing (about 1 minute at h = 181), sets the live parameter files
# (q/NICE 19, q/CLASSMAX_mitm 1, q/CLASSMAX_band 1: one mitm_tail at a time, about 2 GB; edit them while running to change), starts the checkpointed queue with N workers (default 2).
# The run is long (README: ~52 core-hours ESTIMATE).  ./qctl.sh pause | resume | stop | kill | status | workers N | clear-alarm; q/PAUSE q/STOP q/ALARM are honoured by the workers.
cd "$(dirname "$0")"; . ./hconf.sh || exit 1
[ -s stage0/COUNT ] || ./stage0.sh || exit 1
mkdir -p q; [ -e q/NICE ] || echo 19 > q/NICE; [ -e q/CLASSMAX_mitm ] || echo 1 > q/CLASSMAX_mitm; [ -e q/CLASSMAX_band ] || echo 1 > q/CLASSMAX_band
exec ./qctl.sh start ${1:-2}
