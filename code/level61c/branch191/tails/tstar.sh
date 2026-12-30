# tstar.sh (S3, build191/s3): per-family T*.  Sourced by tails_units.s3.sh (needs TD, TSTAR, U1 from hconf.sh).
# Table: $TD/tstar_table.txt (frozen at Tprep from $TD/tstar_table.src), lines "K T U1", '#' comments.  ABSENT table => every family uses the global TSTAR / U1 (legacy behaviour, byte-identical plan).
# PRESENT table => every live family must have an entry, else a loud stop (no silent fallback to the default).
TTAB=${TTAB:-$ROOT/$TD/tstar_table.txt}   # absolute (GP is run from inside tails/)
tstar_has(){ [ -s "$TTAB" ]; }
tstar_of(){ if tstar_has; then awk -v k="$1" '$1 !~ /^#/ && $1 == k { print $2; f = 1 } END { exit !f }' "$TTAB" || { echo "tstar: no entry for family $1 in $TTAB" >&2; return 1; }; else echo "$TSTAR"; fi; }
u1_of(){ if tstar_has; then awk -v k="$1" '$1 !~ /^#/ && $1 == k { print $3; f = 1 } END { exit !f }' "$TTAB" || { echo "tstar: no entry for family $1 in $TTAB" >&2; return 1; }; else echo "$U1"; fi; }
u1max(){ if tstar_has; then awk '$1 !~ /^#/ && $3 + 0 > m { m = $3 + 0 } END { print m }' "$TTAB"; else echo "$U1"; fi; }
# tstar_validate TABLE LIVEFILE : exact checks (GP).  K unique and live; T integer, 3e6 <= T <= 2e7 (cap of the plan, S4 needs 2/T > 1e-10);
# U1 == ceil(1/(2/T - 1/10^10)) (exact rationals).  Prints "OK n" or the first error; returns 1 on error.
tstar_validate(){ local tab=$1 live=$2 r
  r=$( { echo "L = readstr(\"$tab\"); V = eval(Str(\"[\", strjoin(strsplit(readstr(\"$live\")[1], \" \"), \",\"), \"]\")); seen = Set(); n = 0;"
    echo '{ for(i = 1, #L, if(#L[i] == 0 || Vecsmall(L[i])[1] == 35, next); my(t = strsplit(L[i], " "), K, T, u); if(#t != 3, error("bad line ", L[i])); K = eval(t[1]); T = eval(t[2]); u = eval(t[3]);'
    echo '  if(setsearch(seen, K), error("duplicate K ", K)); seen = setunion(seen, Set([K])); if(!setsearch(Set(V), K), error("K not live ", K));'
    echo '  if(type(T) != "t_INT" || T < 3*10^6 || T > 2*10^7, error("T out of [3e6, 2e7] for K ", K)); if(u != ceil(1/(2/T - 1/10^10)), error("U1 mismatch K ", K)); n++);'
    echo '  if(setminus(Set(V), seen) != Set([]), error("live families without entry: ", setminus(Set(V), seen))); print("OK ", n); }'
    echo 'quit;'; } | nice -n 19 gp -q 2>&1 | head -3)
  case "$r" in OK*) echo "$r"; return 0;; *) echo "tstar_validate: $r" >&2; return 1;; esac; }
# stamp files: a unit directory carries "T U1" of the family it was produced with; check before reuse and at Tfin.
tstar_stamp(){ echo "$(tstar_of $2) $(u1_of $2)" > "$1/TSTAR.part" && mv "$1/TSTAR.part" "$1/TSTAR"; }
tstar_check(){ [ -s "$1/TSTAR" ] && [ "$(cat $1/TSTAR)" = "$(tstar_of $2) $(u1_of $2)" ] || { echo "tstar: stamp of $1 ($(cat $1/TSTAR 2>/dev/null)) != table (family $2: $(tstar_of $2) $(u1_of $2))" >&2; return 1; }; }
