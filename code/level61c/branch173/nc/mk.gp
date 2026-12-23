sm=primes(primepi(172));
Fs=[[179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,283,293],[179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,271,277,281,283]];
um=[10664,18057]; cnt=0;
for(f=1,2, F=Fs[f]; W=concat(sm,F); forprime(u=179,um[f], if(u%4!=3,next); if(setsearch(Set(F),u),next); C=vecsort(concat(W,[u])); S=sum(i=1,#C,1/C[i]*1.); if(S<=2,next); write("cores_nc.txt",Str(C)); cnt++));
print(cnt);
