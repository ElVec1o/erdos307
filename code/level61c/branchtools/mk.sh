#!/bin/bash
# mk.sh H : creates ../branchH for the branch "every prime < H in U, H not in U", |U| = 61 (does not overwrite).
# Shared programs are copied; the reference programs mitm.rs / wheel.rs / common.rs are those of ../branch157 with the
# branch prime changed (three lines: the core filter in common.rs, the definition of SEQ in mitm.rs) and built there.
cd "$(dirname "$0")"; H=$1; D=../branch$H
PH=$(echo "p=precprime($H-1); if(!isprime($H)||$H<79||$H>151, p=0); print(p)" | gp -q)
[ "$PH" -gt 0 ] || { echo "bad H"; exit 1; }
[ -e $D ] && { echo "$D exists"; exit 1; }
mkdir -p $D/validation $D/logs $D/rs $D/bg
printf 'H=%s\nPH=%s\n' $H $PH > $D/branch.conf; echo "SECS=0" > $D/rs.conf
cp nearh nearh.rs wit wit.rs wit_check.gp wit_deep.gp bgh.gp bg_chk.gp rs.gp rs_run.gp rs_verify.gp chkh.gp mitm_fast mitm_fast.rs wheel_fast wheel_fast.rs $D/
cp tpl/early.sh tpl/lane.sh tpl/xcheck.sh tpl/verify.sh tpl/verify_rs.sh $D/
sed -e "s/pr.contains(&151) && !pr.contains(&157)/pr.contains(\&$PH) \&\& !pr.contains(\&$H)/" -e "s/branch \"157 not in U\"/branch \"$H not in U\"/" -e "s/that contain 151 and do not contain 157/that contain $PH and do not contain $H/" -e "s/h = 157 (60 primes, contain 151, do not contain 157)/h = $H (60 primes, contain $PH, do not contain $H)/" common157.rs > $D/common.rs
sed -e "s/if n != 157 \&\& /if n != $H \&\& /" -e "s/h=157/h=$H/" -e "s/branch \"157 not in U\"/branch \"$H not in U\"/" mitm.rs > $D/mitm.rs
sed -e "s/h=157/h=$H/" -e "s/branch \"157 not in U\"/branch \"$H not in U\"/" wheel.rs > $D/wheel.rs
grep -q "pr.contains(&$PH) && !pr.contains(&$H)" $D/common.rs && grep -q "if n != $H && " $D/mitm.rs || { echo "sed failed"; exit 1; }
( cd $D && nice -n 19 rustc -C opt-level=3 -C target-cpu=native mitm.rs -o mitm 2>build.err && nice -n 19 rustc -C opt-level=3 -C target-cpu=native wheel.rs -o wheel 2>>build.err ) || { echo "build failed"; exit 1; }
( cd $D && { shasum -a 256 mitm mitm.rs wheel wheel.rs common.rs mitm_fast mitm_fast.rs wheel_fast wheel_fast.rs nearh nearh.rs wit wit.rs *.gp *.sh
  echo "built $(date) with: rustc -C opt-level=3 -C target-cpu=native ; $(rustc --version) ; gp $(gp --version-short)"
  echo "mitm_fast: the binary of ../branch157 (gated there on block main 46); wheel_fast, nearh, wit: built in ../branchtools"
  echo "diff from ../branch157 (mitm.rs, wheel.rs, common.rs):"; diff ../branch157/common.rs common.rs; diff ../branch157/mitm.rs mitm.rs; diff ../branch157/wheel.rs wheel.rs; } > build.log; rm -f build.err )
echo "created $D (H=$H, PH=$PH)"
