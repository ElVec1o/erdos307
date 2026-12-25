cd "$(dirname "$0")"
while [ ! -e ../b/alldone ]; do sleep 60; done
for r in "0 8" "8 16" "16 24" "24 32"; do n=$(echo $r | tr ' ' _); [ -e b$n.log ] && continue; nice -n 19 ./hgtb2 run 10000000000 F173 --ks 4 --g 9 --cache cache --keepcache --bsel $r > b$n.log.part 2> b$n.err && mv b$n.log.part b$n.log; done
rm -rf cache; echo ALLDONE > alldone
