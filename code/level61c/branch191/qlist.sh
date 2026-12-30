#!/bin/bash
# qlist.sh [--full] : PLANNED unit list of branch191 with estimated core-h per unit, totals per class, critical path, wall at 6 and 9 lanes.  Read-only; starts nothing.
# Inputs: stage0/COUNT (NSUP), tails/bandplan.txt (after Tprep; else it is computed here from tails/families.txt if present), H.conf, ../branch181/q/log.txt (measured 181 means, for comparison only).
# Cost model (ESTIMATE, labels in READY.md): idea191_opus sections 1, 3, 4 (181 profile x 2.08 cores, x70 weight units, band fit TB_F = 0.10 + 0.0094 sqrt(1/(S-2)) x1.11 near-critical, mixed x2),
#   synj2 = pi(LCUT) x 75 ns (MEASURED 72-78 ns/prime, load-noisy), G1b tree ~4 core-h in total (idea191_opus G1: +2..6), usieve_prod 1e9 ~1.5 core-h in total (PLAN S2),
#   open fractions as at 181 (13.9% open after wit_deep + rs; G1b kills 42% of them: MEASURED 1,572-core sample).  Past estimates ran about 2x low (PLAN header): the x2 case is printed.
cd "$(dirname "$0")"; . ./hconf.sh || exit 1; FULL=0; [ "$1" = "--full" ] && FULL=1
NSUP=$(sed -nE 's/.* NSUP=([0-9]+) .*/\1/p' stage0/COUNT 2>/dev/null); [ -n "$NSUP" ] || { echo "stage0/COUNT missing"; exit 1; }
BP=${BANDPLAN:-tails/bandplan.txt}   # BANDPLAN: override (estimate runs on a refit plan without touching the frozen one)
# S3: step-1 scale factor from the per-family U1 (bandplan columns 6 = weight, 7 = U1): sum w pi(U1_F) / (sum w pi(3000901)); 1 without the columns (legacy plan)
F1FACT=$(awk 'function pi(x,  l){ l=log(x); return x/l*(1+1/l+2/(l*l)) } NF>=7 { a+=$6*pi($7); b+=$6*pi(3000901) } END { if (b>0) printf "%.4f", a/b; else print 1 }' $BP 2>/dev/null); [ -n "$F1FACT" ] || F1FACT=1
[ -s $BP ] || { echo "tails/bandplan.txt missing (Tprep not run): band units omitted" >&2; BP=/dev/null; }
awk -v f1=$F1FACT -v nsup=$NSUP -v chk=$CHK -v lcut=$LCUT -v nbs=$NB_SYNJ -v bpu=$BPU -v tbpu=${TAILS_BPU:-4} -v grp=${TAILS_GRP:-5} -v h1=${H1:-1} -v gmf=$GEN_MF -v full=$FULL -v kl=$KL '
function ceil(x){ return (x==int(x))?x:int(x)+1 }
function pi(x,  l){ l=log(x); return x/l*(1+1/l+2/(l*l)) }
function unit(name, cls, h){ n[name]=1; cnt[cls]++; sum[cls]+=h; if (h>mx[cls]) mx[cls]=h; tot+=h; if (full) printf "%-16s %-6s %8.3f core-h\n", name, cls, h }
function pfx(name){ sub(/[_0-9].*$/, "", name); return name }
BEGIN{
  nch=ceil(nsup/chk); open=nsup*0.139*0.58; nf=ceil(open/gmf)
  # generic A: 181 measured 3.76 core-h on 76 chunks x 2.08 cores, plus G1b tree 4.0 in total
  for(i=0;i<nch;i++) unit(sprintf("A_%02d",i),"gp",(3.76*2.08+4.0)/nch)
  unit("prep","light",0.01); unit("Afin","light",0.01)
  # synj2 stage B: pi(lcut) primes x 75 ns split in nbs ranges (equal width, early ranges denser: equal split used), + 20 s load per unit
  ps=pi(lcut)*75e-9/3600; for(i=0;i<nbs;i++) unit(sprintf("Bs_%02d",i),"synj",ps/nbs+20/3600); unit("Bfin","light",0.01)
  unit("Cgate","mitm",0.15); unit("Cprep","light",0.05)
  # generic C: Opus ~21 core-h in total (181 real 21.45 x open ratio, G3 LCUT 8e12 and G1 applied), nb blocks per file ~96 (181 plan at 2e12; at 8e12 NOT measured, see READY)
  nbf=96; nu=ceil(nbf/bpu); for(f=0;f<nf;f++) for(i=0;i<nu;i++) unit(sprintf("C_mcA_%02d_%02d",f,i),"mitm",21.0/(nf*nu))
  gcu=nf*nu
  # tails: weight units = 52 pure + 9 mixed x 2 (live 61 families); step 1 per weight: T1A 0.23 x 0.75 (S2) ; T1C 1.30 x 0.75 x 0.8 (LCUT); chunks of 2000 cores ~20 per weight (181: 264 / 13)
  W=70; nta=W*20; for(i=0;i<nta;i++) unit(sprintf("T1A_%04d",i),"gp",f1*W*0.23*0.75/nta)
  unit("Tprep","light",0.01); unit("T1Cprep","light",0.05)
  for(i=0;i<nbs;i++) unit(sprintf("T1S_%02d",i),"synj",ps/nbs+20/3600)
  ntc=ceil(W*32000*0.75/1e5); npass=ceil(ntc/grp); ntu=npass*ceil(104/tbpu); t1c=f1*W*1.30*0.75*0.8; if (h1==1) t1c-=10.0*f1; t1c-=(ntc-npass)*1.0; if (t1c<1) t1c=1; for(i=0;i<ntu;i++) unit(sprintf("T1C_%04d",i),"mitm",t1c/ntu); unit("Tgate","mitm",0.15)
  unit("Tsub","light",0.02); unit("Tfin","light",0.0)
  for(i=0;i<62;i++) unit(sprintf("Tsv_%02d",i),"sieve",f1*1.5/62)   # S2 sieve to 1e9: 61 families + nc (GUESS: PLAN says +1.5 in total)
}
{ # bandplan lines: K cost nunits nbper
  K=$1; c=$2; nu2=$3; for(j=0;j<nu2;j++) unit(sprintf("TB_F%d_%d",K,j),"band",c/nu2); unit(sprintf("TE_F%d",K),"band",0.03*((c>1)?1:1)); bc+=c; nbu+=nu2; if (c>bmax) bmax=c; if (nu2>0 && c/nu2>bumax) bumax=c/nu2 }
END{
  printf "\n== branch191 planned units (ESTIMATE; NSUP %d, chunks %d, open generic ~%d in %d file(s), LCUT %s) ==\n", nsup, nch, open, nf, lcut
  printf "%-7s %7s %10s %12s\n", "class", "units", "core-h", "longest unit"
  split("gp synj mitm band sieve light", cl, " ")
  for(k=1;k<=6;k++){ c=cl[k]; printf "%-7s %7d %10.1f %9.2f h\n", c, cnt[c], sum[c], mx[c] }
  printf "TOTAL   %7s %10.1f core-h   (band part %.1f from the family fit, %d band units, largest family %.1f)\n", "", tot, bc, nbu, bmax
  # dependency chain: prep, A (longest), Afin, Cgate, Cprep, C (longest); tails: Tsv, T1A, T1Cprep, T1C
  cp1=0.01+mx["gp"]+0.01+0.15+0.05+mx["mitm"]; cp2=0.02+mx["sieve"]+mx["gp"]+0.05+mx["mitm"]
  printf "critical path (chain, longest units, no queueing): generic %.2f h, tails %.2f h, band longest unit %.2f h\n", cp1, cp2, bumax
  eff6=6.0; eff9=9*0.88   # 0.88 = per-lane speed at 9 lanes (split191: -12%% going from 3 to 9 lanes, ESTIMATE)
  printf "wall = total / lanes:  6 effective lanes %.1f h (%.1f d); 9 lanes at 0.88 speed %.1f h (%.1f d)\n", tot/eff6, tot/eff6/24, tot/eff9, tot/eff9/24
  printf "x2 slip case (past estimates ran about 2x low):  6 lanes %.1f h (%.1f d); 9 lanes %.1f h (%.1f d)\n", 2*tot/eff6, 2*tot/eff6/24, 2*tot/eff9, 2*tot/eff9/24
  printf "S3 step-1 factor f1 = %.4f (1 = global T* = 6e6); G2+H1 on tails: %d files in %d pass(es), T1C %.1f core-h (old join, no G2: %.1f; H1 -10 x f1 and G2 -1.0 per saved list are ESTIMATES from build191/g2h1)\n", f1, ntc, npass, t1c, f1*W*1.30*0.75*0.8
  printf "units listed: %d (A %d, Bs %d, C %d, T1A %d, T1S %d, T1C %d in %d pass(es), band %d)\n", (nch + nbs + gcu + nta + nbs + ntu + nbu + 80), nch, nbs, gcu, nta, nbs, ntu, npass, nbu
}' $BP
