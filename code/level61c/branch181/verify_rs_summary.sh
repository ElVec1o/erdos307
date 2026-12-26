#!/bin/bash
# verify_rs_summary.sh : summarizes rs_verify.out (concatenated runner outputs; chunks 00..NCH-1) against the recount.  Usage: ./verify_rs_summary.sh [rs_verify.out]
cd "$(dirname "$0")"; f=${1:-rs_verify.out}; N=$(cat generic/NCH)
awk -v N=$N '/VERIFIED/{v++} /problems/{ if ($0 !~ /problems 0$/) bad++; c+=$4; cl+=$6; o+=$(NF-2)} END{print "chunks VERIFIED", v+0, "of", N, "; chunks with problems", bad+0, "; cores", c, "closed", cl, "open", o}' $f
echo "PROBLEM lines: $(grep -c PROBLEM $f)"; echo "distinct chunks: $(grep -o '^chunk [0-9]*' $f | sort -u | wc -l | tr -d ' ')"
