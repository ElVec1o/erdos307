\\ bg_chk.gp : independent check of the batch-gcd certificates.  Variables: FILE (input cores of bgh.gp), CERT, OPEN.
\\ Each line of CERT is [L, s, w]: w prime (trial division), w | F + 2sM, M^((w-1)/2) = -1 mod w; and the cores of
\\ CERT and OPEN together are exactly the cores of FILE (CERT and OPEN each in the order of FILE).
{my(V=readvec(CERT), U=readvec(OPEN), W=readvec(FILE), ok=0, bad=0, i=1, j=1, mis=0);
 for(i=1,#V, my(L=V[i][1], s=V[i][2], w=V[i][3], M=1, F=0, pr=1, d=3);
   for(k=1,#L, M*=L[k]); for(k=1,#L, F+=M/L[k]);
   if(w<3 || w%2==0, pr=0); while(pr && d*d<=w, if(w%d==0, pr=0); d+=2);
   my(c=F+2*s*M);
   if(pr && (s==1 || s==-1) && c%w==0 && lift(Mod(M,w)^((w-1)/2))==w-1, ok++, bad++; print("BAD ",i)));
 i=1; j=1;
 for(k=1,#W, if(i<=#V && V[i][1]==W[k], i++, if(j<=#U && U[j]==W[k], j++, mis++)));
 if(i!=#V+1 || j!=#U+1 || #V+#U!=#W, mis++);
 print("certificates: ",#V," ok ",ok," bad ",bad,"  open ",#U,"  input ",#W,"  partition problems ",mis,"  ",if(bad==0&&mis==0,"BG VERIFIED","BG PROBLEM"));}
quit
