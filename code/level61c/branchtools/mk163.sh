#!/bin/bash
# mk163.sh : copy of mk.sh for H = 163 (previous prime 157).  Creates ../branch163 (does not overwrite).  Nothing in
# branchtools is changed.  Differences from mk.sh:
#  - the reference sources are those of branchtools (the 151/157 template); the branch prime becomes 157 -> 163 and
#    the core filter "contains 151, not 157" becomes "contains 157, not 163";
#  - prime table bound 3000 -> 6000 in mitm.rs AND in mitm_fast.rs (cores with S > 2 at h = 163 contain primes up to
#    4421; with the bound 3000 `plan` would panic on an index, it could not give a wrong answer).  So mitm_fast is
#    REBUILT here from the patched source (four lines), it is not the binary gated on branch157; it is gated again:
#    see validation/gate_mitm_fast.log (written by the gate run of 2026-12-11; the commands are in validation/gate_mitm_fast.log).
cd "$(dirname "$0")"; H=163; PH=157; D=../branch$H
[ -e $D ] && { echo "$D exists"; exit 1; }
mkdir -p $D/validation $D/logs $D/rs $D/bg
printf 'H=%s\nPH=%s\n' $H $PH > $D/branch.conf; echo "SECS=0" > $D/rs.conf
cp nearh nearh.rs wit wit.rs wit_check.gp wit_deep.gp bgh.gp bg_chk.gp rs.gp rs_run.gp rs_verify.gp chkh.gp wheel_fast wheel_fast.rs $D/
cp tpl/early.sh tpl/lane.sh tpl/xcheck.sh tpl/verify.sh tpl/verify_rs.sh $D/
sed -e "s/pr.contains(&151) && !pr.contains(&157)/pr.contains(\&$PH) \&\& !pr.contains(\&$H)/" -e "s/branch \"157 not in U\"/branch \"$H not in U\"/" -e "s/that contain 151 and do not contain 157/that contain $PH and do not contain $H/" -e "s/h = 157 (60 primes, contain 151, do not contain 157)/h = $H (60 primes, contain $PH, do not contain $H)/" common157.rs > $D/common.rs
sed -e "s/if n != 157 \&\& /if n != $H \&\& /" -e "s/h=157/h=$H/" -e "s/branch \"157 not in U\"/branch \"$H not in U\"/" \
    -e 's/(2\.\.3000u64)/(2..6000u64)/' -e 's/vec!\[0u64; 3000\]/vec![0u64; 6000]/' -e 's/vec!\[u16::MAX; 3000\]/vec![u16::MAX; 6000]/' -e 's/for n in 2\.\.3000u64/for n in 2..6000u64/' mitm.rs > $D/mitm.rs
sed -e 's/(2\.\.3000u64)/(2..6000u64)/' -e 's/vec!\[0u64; 3000\]/vec![0u64; 6000]/' -e 's/vec!\[u16::MAX; 3000\]/vec![u16::MAX; 6000]/' -e 's/for n in 2\.\.3000u64/for n in 2..6000u64/' mitm_fast.rs > $D/mitm_fast.rs
sed -e "s/h=157/h=$H/" -e "s/branch \"157 not in U\"/branch \"$H not in U\"/" wheel.rs > $D/wheel.rs
grep -q "pr.contains(&$PH) && !pr.contains(&$H)" $D/common.rs && grep -q "if n != $H && " $D/mitm.rs || { echo "sed failed"; exit 1; }
[ $(grep -c '6000' $D/mitm.rs) = 4 ] && [ $(grep -c '6000' $D/mitm_fast.rs) = 4 ] && ! grep -q '3000u64\|; 3000\]' $D/mitm.rs $D/mitm_fast.rs || { echo "table sed failed"; exit 1; }
( cd $D && nice -n 19 rustc -C opt-level=3 -C target-cpu=native mitm.rs -o mitm 2>build.err && nice -n 19 rustc -C opt-level=3 -C target-cpu=native wheel.rs -o wheel 2>>build.err && nice -n 19 rustc -C opt-level=3 -C target-cpu=native mitm_fast.rs -o mitm_fast 2>>build.err ) || { echo "build failed"; exit 1; }
( cd $D && { shasum -a 256 mitm mitm.rs wheel wheel.rs common.rs mitm_fast mitm_fast.rs wheel_fast wheel_fast.rs nearh nearh.rs wit wit.rs *.gp *.sh
  echo "built $(date) with: rustc -C opt-level=3 -C target-cpu=native ; $(rustc --version) ; gp $(gp --version-short)"
  echo "mitm_fast: REBUILT here from ../branchtools/mitm_fast.rs with the prime table bound 3000 -> 6000; wheel_fast, nearh, wit: built in ../branchtools"
  echo "diff from ../branchtools (mitm_fast.rs):"; diff ../branchtools/mitm_fast.rs mitm_fast.rs
  echo "diff from ../branch157 (mitm.rs, wheel.rs, common.rs):"; diff ../branch157/common.rs common.rs; diff ../branch157/mitm.rs mitm.rs; diff ../branch157/wheel.rs wheel.rs; } > build.log; rm -f build.err )
echo "created $D (H=$H, PH=$PH)"
