#!/bin/bash
# usage: mkcand.sh out files...  -> cand_in.gp
cat "$@" | perl -ne 'if(/^CAND0 tq=(\d+) B=(\d+) S=(\[.*?\]) K=(\[.*?\]) rho=(\d+)/){print "C0($1,$2,$3,$4,$5);\n"} elsif(/^CAND tp=(\d+) tq=(\d+) i=(\d+) S=(\[.*?\]) K=(\[.*?\]) r=(\d+) t=(\d+)/){print "C1($1,$2,$3,$4,$5,$6,$7);\n"}' > cand_in.gp
