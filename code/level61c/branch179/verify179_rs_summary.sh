#!/bin/bash
# summarizes the rs_verify runs of generic/rs chunks 00..64 (outputs /private/tmp/claude-501/s/877942808461/scratchpad/rsvA.out rsvB.out; copy to rs_verify.out when done)
cat /private/tmp/claude-501/s/877942808461/scratchpad/rsvA.out /private/tmp/claude-501/s/877942808461/scratchpad/rsvB.out | awk '/VERIFIED/{v++} /problems/{ if ($0 !~ /problems 0$/) bad++; c+=$4; cl+=$6; o+=$(NF-3)} END{print "chunks VERIFIED", v+0, "of 65; chunks with problems", bad+0}'
cat /private/tmp/claude-501/s/877942808461/scratchpad/rsvA.out /private/tmp/claude-501/s/877942808461/scratchpad/rsvB.out | grep -c PROBLEM
