#!/bin/bash
# hconf.sh : sourced by every script of this folder.  Defines H CORE_N CANDB (+ plan A parameters) and the derived PREV NSM K KF HNEXT KL, exports BRANCH_H / CORE_N for the Rust programs.
# H must come from H.conf: no default, loud stop.  The folder name must be branch<H> (a copied folder with a forgotten H edit stops here) unless H_OVERRIDE is set (tests only).
_hd=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd); ROOT=${ROOT:-$_hd}
[ -f $_hd/H.conf ] || { echo "hconf: no H.conf in $_hd" >&2; return 1 2>/dev/null || exit 1; }
. $_hd/H.conf
if [ -n "$H_OVERRIDE" ]; then echo "hconf: WARNING H_OVERRIDE=$H_OVERRIDE replaces H.conf (H=$H); tests only" >&2; H=$H_OVERRIDE
else [ "$(basename $_hd)" = "branch$H" ] || { echo "hconf: folder $(basename $_hd) does not match H=$H of H.conf (expected branch$H)" >&2; return 1 2>/dev/null || exit 1; }; fi
[ -n "$H" ] || { echo "hconf: H not set" >&2; return 1 2>/dev/null || exit 1; }
export H CORE_N CANDB LCUT TSTAR U1 USIEVE_T G1X NB_SYNJ BPU
_d=$(gp -q $_hd/derive.gp 2>&1) || { echo "hconf: derive.gp failed: $_d" >&2; return 1 2>/dev/null || exit 1; }
case "$_d" in *rror*) echo "hconf: $_d" >&2; return 1 2>/dev/null || exit 1;; esac
eval "$_d"; export PREV NSM K KF HNEXT KL BRANCH_H=$H
# CHK = cores per generic chunk.  split -a 2 allows at most 100 chunks (suffixes 00..99), so CHK must be >= ceil(NSUP/100); 191 has NSUP 9,454,471 -> 60000 gave 158 chunks and prep failed (2026-12-28). qunits.sh prep now checks this before splitting.
export CHK=${CHK:-100000} GEN_MF=${GEN_MF:-300000}
TAG=h$H
