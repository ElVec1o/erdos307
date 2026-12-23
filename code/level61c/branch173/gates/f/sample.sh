#!/bin/bash
# sample killed cores: every 12th line of each generic chunk that is NOT in the wit_deep survivor file NN.s1; output one file killed_sample.txt
cd "$(dirname "$0")/../.."
: > gates/f/killed_sample.txt
for f in generic/chunks/g_??; do c=${f##*_}
  awk 'NR%12==1' $f | grep -v -x -F -f generic/rs/$c.s1 >> gates/f/killed_sample.txt
done
wc -l gates/f/killed_sample.txt
