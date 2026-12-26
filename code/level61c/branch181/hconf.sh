#!/bin/bash
# hconf.sh : sourced by every script of this folder (qworker, qctl, qunits, tails_units, gates).  Defines H CORE_N CANDB and the derived
# PREV NSM K KF HNEXT KL, and exports BRANCH_H / CORE_N for the Rust programs.  H must come from H.conf: no default, loud stop.
_hd=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd); ROOT=${ROOT:-$_hd}
[ -f $_hd/H.conf ] || { echo "hconf: no H.conf in $_hd" >&2; return 1 2>/dev/null || exit 1; }
. $_hd/H.conf
if [ -n "$H_OVERRIDE" ]; then echo "hconf: WARNING H_OVERRIDE=$H_OVERRIDE replaces H.conf (H=$H); tests only" >&2; H=$H_OVERRIDE; fi
[ -n "$H" ] || { echo "hconf: H not set" >&2; return 1 2>/dev/null || exit 1; }
export H CORE_N CANDB
_d=$(gp -q $_hd/derive.gp 2>&1) || { echo "hconf: derive.gp failed: $_d" >&2; return 1 2>/dev/null || exit 1; }
case "$_d" in *rror*) echo "hconf: $_d" >&2; return 1 2>/dev/null || exit 1;; esac
eval "$_d"; export PREV NSM K KF HNEXT KL BRANCH_H=$H
TAG=h$H
