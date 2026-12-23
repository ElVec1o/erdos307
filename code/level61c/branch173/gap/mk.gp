sm=primes(primepi(172));
F=[179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,277,281,293]; W=concat(sm,F);
SW=sum(i=1,#W,1/W[i]*1.); print("2-S(W)=",2-SW," 1/d=",1/(2-SW)," n1=",sum(i=1,#W,W[i]%4==1));
\\ GAP 2 cores: u = 1 mod 4, S>2 (all u from 179: u<=6400 duplicates the generic list, harmless)
forprime(u=179,6733, if(u%4!=1,next); if(setsearch(Set(F),u),next); C=vecsort(concat(W,[u])); if(sum(i=1,#C,1/C[i]*1.)>2, write("gap2_cores.txt",Str(C))));
\\ GAP 1 core: W18057 u {18059}
F2=[179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,271,277,281,283]; W2=concat(sm,F2); S2=sum(i=1,#W2,1/W2[i]*1.);
print("W18057: 2-S=",2-S2," 1/d=",1/(2-S2)); C=vecsort(concat(W2,[18059])); SC=sum(i=1,#C,1/C[i]*1.); print("core S=",SC," 2-S=",2-SC," ymax=",1/(2-SC)); write("gap1_core.txt",Str(C));
