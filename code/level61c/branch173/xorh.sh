#!/bin/bash
x=0
for h in $(cat $1/main_*.log | grep '^BLOCK' | sed -E 's/.*hash ([0-9a-f]+).*/\1/'); do x=$(( x ^ 0x$h )); done
printf "%s xor %016x\n" $1 $x
