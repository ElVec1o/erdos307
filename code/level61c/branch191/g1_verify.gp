\\ g1_verify.gp: independent recheck of the certificates written by g1_run (CERTFILE holds one vector [[core index, side, kind, data], ...]).
\\ wit: p prime, p | c, p does not divide M, (M|p) = -1.  J: cof | c, gcd(cof, M) = 1, cof odd, (M|cof) = -1 (Jacobi, valid for composite cof).
\\ A / B: the factorisation multiplies back to c, every factor is a proven prime, rs_enum finds no double square (re-run).
read("rs.gp");
g1_verify(FILE, STEP, CERTFILE) = {
  my(V=readvec(FILE), S=List(), cert=readvec(CERTFILE), bad=0, nw=0, nj=0, nab=0);
  forstep(i=1,#V,STEP, listput(S,V[i])); V=0; cert=if(#cert, cert[1], []);
  foreach(cert, z, my(i=z[1], sd=z[2], kd=z[3], dt=z[4], L=S[i], M=vecprod(L), F=rs_ad(L), c=if(sd==1,F+2*M,F-2*M), ok=0);
    if(kd=="wit", ok=isprime(dt) && c%dt==0 && M%dt!=0 && kronecker(M,dt)==-1; nw++,
    if(kd=="J", ok=(c%dt==0) && gcd(dt,M)==1 && dt%2==1 && kronecker(M,dt)==-1; nj++,
      my(pe=dt, P=1, c2=if(sd==1,F-2*M,F+2*M)); foreach(pe,q, P*=q[1]^q[2]); ok=(P==c) && vecmin(vector(#pe,k,isprime(pe[k][1])))==1;
      if(ok, my(r=rs_enum(c, pe, c2, M, M)); ok=(!(r===0)) && #r[2]==0); nab++));
    if(!ok, bad++; print("BAD CERT ",z[1]," ",z[2]," ",z[3])));
  print("g1_verify: ",#cert," certificates (wit ",nw," J ",nj," A/B ",nab,"), bad ",bad); bad; }
