# trow K : T*_F of family K from the frozen table tails/tstar_table.txt (6000000 when there is no table).  Sourced by the plant gates (S3).
trow(){ awk -v k=$1 '$1 !~ /^#/ && $1==k {print $2}' tstar_table.txt 2>/dev/null | grep . || echo 6000000; }
