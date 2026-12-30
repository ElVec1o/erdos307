#!/bin/bash
# gates_g2h1.sh SCRATCH : G2 + H1 gates of build191/g2h1 re-run AT INTEGRATION with the integrated bin/mitm_g2h1 (h=181 sample cores of build191/g2h1, block 45, KL 41, LCUT 8e12, NT 1, nice 10, RSS watchdog 8 GB via wd.sh).
# Prints PASS/FAIL lines.  ~25 min at load 13.  SCRATCH must be fresh.
R=$(cd "$(dirname "$0")" && pwd); S=$1; [ -n "$S" ] && [ -z "$(ls -A $S 2>/dev/null)" ] || { echo "scratch $S must be fresh and empty"; exit 2; }; mkdir -p $S; D=$R/../build191/g2h1; P=0; F=0
ok(){ if [ "$1" = 0 ]; then echo "PASS $2"; P=$((P+1)); else echo "FAIL $2"; F=$((F+1)); fi; }
export BRANCH_H=181 CORE_N=60 BAND_LO=4035225266123964416; B=$R/bin/mitm_g2h1
cmp -s $R/mitm_g2h1.rs $D/mitm_g2h1.rs; ok $? "integrated mitm_g2h1.rs == build191/g2h1/mitm_g2h1.rs (the gated source)"
run(){ tag=$1; files=$2; shift 2; $R/wd.sh $S/$tag.txt $S/$tag.err $B run $files 41 8e12 0 1 45 46 "$@"; }
dn(){ grep -h "^DONEF file $2 " $S/$1.txt | head -1; }; fld(){ echo "$1" | awk -v k="$2" '{for(i=1;i<NF;i++) if($i==k) print $(i+1)}'; }
cd $D
H1=0 AUDIT=1 run A0 var300.txt; H1=1 run A1 var300.txt
a=$(dn A0 0); b=$(dn A1 0); [ -n "$a" ] && [ "$(fld "$a" n8) $(fld "$a" hash8)" = "$(fld "$b" exact) $(fld "$b" hash)" ] && [ "$(fld "$a" exact)" -gt "$(fld "$b" exact)" ]; ok $? "H1=1 hits == old-join hits passing mod8_ok (n8 $(fld "$a" n8) of $(fld "$a" exact), hash equal); var300 (T1 in {2,6})"
H1=1 run M1 va.txt,vb.txt,vc.txt; for i in a b c; do H1=1 run S1$i v$i.txt; done
k=0; for i in a b c; do x=$(dn M1 $k); y=$(dn S1$i 0); [ -n "$x" ] && [ "$(fld "$x" exact) $(fld "$x" hash)" = "$(fld "$y" exact) $(fld "$y" hash)" ]; ok $? "G2: file $k of one 3-file pass == single run of v$i.txt (exact $(fld "$x" exact), hash $(fld "$x" hash))"; k=$((k+1)); done
grep -q "^ENDBLK 45" $S/M1.txt && grep -c '^BF 45' $S/M1.txt | grep -q '^3$'; ok $? "G2 pass output: ENDBLK 45 and 3 BF lines"
H1=1 run P1 var300.txt 20 nopf; grep -q 'PLANT found 20 of 20' $S/P1.txt; ok $? "plants 20/20 with H1=1 (var300)"
H1=0 run P0 c300.txt 20 nopf; grep -q 'PLANT found 20 of 20' $S/P0.txt; ok $? "plants 20/20 with H1=0 (c300, old join)"
for n in 1 2 3 4 5 6 7; do nd=$(diff $R/mitm_g2h1.rs mut/m$n.rs | grep -c '^[<>]'); H1=1 $R/wd.sh $S/Mut$n.txt $S/Mut$n.err ./mut/m$n run var300.txt 41 8e12 0 1 45 46 20 nopf > /dev/null 2>&1
  { grep -q 'PLANT found 20 of 20' $S/Mut$n.txt && ! grep -q 'H1: the join' $S/Mut$n.err; } && r=1 || r=0; ok $((r)) "mutant $n ($nd differing source lines) caught: $(grep -h '^PLANT' $S/Mut$n.txt) $(grep -c 'H1: the join' $S/Mut$n.err) assert"; done
echo "SUMMARY PASS $P FAIL $F"
