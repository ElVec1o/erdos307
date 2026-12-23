#!/bin/bash
# summarize sliver scan: run when out/ has 128 .res
cd /private/tmp/claude-501/s/877942808461/scratchpad/edge1
echo "res files: $(ls out/*.res | wc -l) (need 128); fails: $(cat fail.txt 2>/dev/null | wc -l)"
echo "ALL (window entries) lines: $(cat out/*.res | grep -c '^ALL')"
echo "NOFLOAT/SAMENOFLOAT/SURV/SAMESURV lines: $(cat out/*.res | grep -c '^NOFLOAT\|^SAMENOFLOAT\|^SURV\|^SAMESURV')"
echo "sum of RESULT hits / nonpos:"; cat out/*.res | grep '^RESULT' | awk '{h+=$5; np+=$17; b+=$3} END{print "blocks",b,"hits",h,"nonpos",np}'
