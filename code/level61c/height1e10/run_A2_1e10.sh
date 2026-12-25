cd "$(dirname "$0")"
while [ ! -e ../a/alldone ]; do sleep 60; done
for k in $(seq 0 31); do [ -e c$k.done ] && continue; nice -n 19 ./hgtA2 runc 10000000000 173 3 0 1 psh=$k npsh=32 > c$k.out.part 2> c$k.err && mv c$k.out.part c$k.out && touch c$k.done; done
[ -e s.done ] || { nice -n 19 ./hgtA2 runs 10000000000 173 1 0 1 > s.out.part 2> s.err && mv s.out.part s.out && touch s.done; }
echo ALLDONE > alldone
