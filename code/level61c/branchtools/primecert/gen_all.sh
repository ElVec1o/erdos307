#!/bin/bash
# gen_all.sh RSDIR OUTDIR : write OUTDIR/pc_<k>.txt for every RSDIR/cert_<k>.txt (gen.gp; one thread, nice 19).
# Skips chunks whose pc_<k>.txt already exists (written through a .part file).
T="$(cd "$(dirname "$0")" && pwd)"; RS="$1"; OUT="$2"; mkdir -p "$OUT"
for c in "$RS"/cert_???.txt; do k=${c##*/cert_}; k=${k%.txt}
  [ -f "$OUT/pc_$k.txt" ] && continue
  rm -f "$OUT/pc_$k.txt.part"
  ( echo "CERT=\"$c\"; OUT=\"$OUT/pc_$k.txt.part\";"; cat "$T/gen.gp" ) | nice -n 19 gp -q -s 1000000000 || exit 1
  [ -f "$OUT/pc_$k.txt.part" ] || touch "$OUT/pc_$k.txt.part"
  mv "$OUT/pc_$k.txt.part" "$OUT/pc_$k.txt"
done
echo "GEN DONE $RS"
