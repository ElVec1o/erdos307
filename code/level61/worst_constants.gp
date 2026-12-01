\\ worst_constants.gp : for every decided core of a level61_family log, the worst case of the two small quantities used in the
\\ proof of prop:level61cores, and the least slack cutoff - A_(k-2).
\\ Input: a file "decided.txt" with lines "d omega cutoff", made by
\\   grep '^RUN' run.log | sed 's/RUN d=\([0-9]*\) omega=\([0-9]*\) k=\([0-9]*\) d.=[0-9]* cutoff=\([0-9]*\).*/\1 \2 \4/' > decided.txt
nd(n)={my(f=factor(n)[,1]);n*sum(i=1,#f,1/f[i])};
{my(V=readstr("decided.txt"),wd=-oo,we=-oo,minsl=oo);
 for(i=1,#V, my(a=strsplit(V[i]," "),d=eval(a[1]),w=eval(a[2]),cut=eval(a[3]),dp=nd(d),k=60-w,A=List(),p=2);
   while(#A<k, if(d%p&&dp%p,listput(A,p)); p=nextprime(p+1));
   my(Rm=prod(j=1,k-1,A[j]),Ek=prod(j=1,k,A[j]));
   wd=max(wd,log(1.*d^2/(dp*Rm))/log(10)); we=max(we,log(1.*d^2/(dp*Ek))/log(10));
   minsl=min(minsl,cut-A[k-2]));
 print("cores ",#V," worst log10 delta = ",wd," worst log10 eps = ",we," min(cutoff - A_(k-2)) = ",minsl)}
quit
