#!/bin/bash
# run_gp.sh SCRIPT 'GP assignments;'  : runs a GP script with variables preset, one thread, nice 19
cd "$(dirname "$0")"
( echo "$2"; cat "$1" ) | nice -n 19 gp -q -s 400000000 2>&1
