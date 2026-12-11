\\ rs_test.gp : controls for rs.gp.  (a) random small instances against brute force over all y <= ymax;
\\ (b) planted double squares, small; (c) planted double squares at the size of real cores (A about 115 digits,
\\ product of primes that rho/ECM finds), timed factoring; (d) the second modulus forced, against brute force.  Run from branch157/:  ./run_gp.sh validation/rs_test.gp ''
read("rs.gp");
setrand(20261210);
{ my(n=0, mism=0, st=Map(), nonempty=0);
  \\ (a) brute force
  for(it=1,4000, my(c=random(5000)+2, X=2*random(20000)+3, X2=2*random(3000)+1, ymax=random(3000)+1, r, bf=List());
    if(gcd(c,X)!=1 || gcd(c,X2)!=1, next);
    r=rs_close(X, X2, c, ymax, 0); n++;
    mapput(st, r[1], if(mapisdefined(st,r[1]),mapget(st,r[1]),0)+1);
    for(y=1,ymax, if(issquare(X*y+c) && issquare(X2*y+c), listput(bf,y)));
    if(#bf, nonempty++);
    if(r[1]=="open", mism++; print("unexpected open ",[X,X2,c,ymax]),
       r[1]=="wit", if(#bf, mism++; print("WITNESS BUT SOLUTION ",[X,X2,c,ymax])); my(p=r[2][2]); if(!(isprime(p) && [X,X2][r[2][1]]%p==0 && kronecker(c,p)==-1), mism++),
       if(vecsort(r[4])!=Vec(bf) || (r[1]=="HIT")!=(#bf>0), mism++; print("MISMATCH ",[X,X2,c,ymax]," ",r[4]," ",Vec(bf)))));
  my(K=Vec(st)); print("(a) brute force: instances ",n,"  status ",vector(#K,i,[K[i],mapget(st,K[i])]),"  with a solution ",nonempty,"  mismatches ",mism); }
{ my(n=0, missed=0, opn=0);
  \\ (b) planted, small: y prime, s, t with t = +-s mod y; X = odd, c = s^2 - y X, X2 = (t^2 - c)/y
  while(n<3000, my(y=nextprime(random(10^4)+3), s=random(10^6)+10^3, X, c, t, X2, r);
    X=(s^2\y)-random(50); if(X%2==0, X--); if(X<3, next); c=s^2-y*X; if(c<=0, next);
    t=if(random(2), s%y, y-s%y)+y*random(30); if(t^2<=c, next); X2=(t^2-c)/y;
    if(denominator(X2)!=1 || X2%2==0 || gcd(c,X)!=1 || gcd(c,X2)!=1, next);
    n++; r=rs_close(X, X2, c, y+random(1000), 0);
    if(r[1]=="open", opn++, if(r[1]!="HIT" || !vecsearch(vecsort(r[4]),y), missed++; print("MISSED ",[X,X2,c,y]))));
  print("(b) planted small: ",n,"  open ",opn,"  missed ",missed); }
{ my(n=0, mism=0, st=Map(), planted=0);
  \\ (d) side 2 forced: X about 45 digits (usually not factored by trial division, secs = 0), X2 small.  Planted y
  \\ (t, X2 small, c = t^2 - y X2, s = +-t + k y with k huge, X = (s^2 - c)/y) and brute force over all y <= ymax.
  while(n<3000, my(y=nextprime(random(2000)+3), t=random(3000)+50, X2, c, s, X, ymax, r, bf=List());
    X2=(t^2\y)-random(40); if(X2%2==0, X2--); if(X2<3, next); c=t^2-y*X2; if(c<=0, next);
    s=if(random(2), t%y, y-t%y)+y*(10^20+random(10^24)); X=(s^2-c)/y;
    if(denominator(X)!=1 || X%2==0 || gcd(c,X)!=1 || gcd(c,X2)!=1, next);
    if(random(3)==0, X+=2*random(1000); if(gcd(c,X)!=1, next), planted++);   \\ one third: perturbed, usually no solution
    ymax=y+random(1500); n++; r=rs_close(X, X2, c, ymax, 0);
    mapput(st, r[1], if(mapisdefined(st,r[1]),mapget(st,r[1]),0)+1);
    for(z=1,ymax, if(issquare(X*z+c) && issquare(X2*z+c), listput(bf,z)));
    if(r[1]=="open", mism++; print("unexpected open ",[X,X2,c,ymax]),
       r[1]=="wit", if(#bf, mism++; print("WITNESS BUT SOLUTION ",[X,X2,c,ymax])),
       if(vecsort(r[4])!=Vec(bf) || (r[1]=="HIT")!=(#bf>0), mism++; print("MISMATCH ",[X,X2,c,ymax]," ",r[4]," ",Vec(bf)))));
  my(K=Vec(st)); print("(d) side 2 forced, brute force: instances ",n," (unperturbed plants ",planted,")  status ",vector(#K,i,[K[i],mapget(st,K[i])]),"  mismatches ",mism); }
{ my(n=0, missed=0, opn=0, viaA=0, viaB=0);
  \\ (c) planted at real size.  Y = product of 10 primes of 10-11 digits (about 108 digits, found by rho/ECM), y prime,
  \\ r0 = sqrtint(y Y) + j, c = r0^2 - y Y (so c < Y/4), second square r1 = +-r0 + k y, Z = (r1^2 - c)/y.
  \\ even n: (X, X2) = (Y, Z) with Z about Y/1000 (closure through side 1); odd n: (X, X2) = (Z, Y) with Z about
  \\ 1000 Y (side 1 is not factored in time, closure through side 2).
  while(n<30, my(Y=prod(i=1,10,nextprime(random(10^11)+10^10)), y=nextprime(random(10^12)+10^9), r0, c, r1, Z, r, side=n%2, K);
    r0=sqrtint(y*Y)+1+random(sqrtint(Y\y)\2000+1); c=r0^2-y*Y; if(c<=0 || c>=Y\4 || y>=c, next);
    K=if(side==0, sqrtint(Y\(1000*y)), 30*(r0\y));
    r1=if(random(2), r0%y, y-r0%y)+y*(K+random(1000)); if(r1^2<=c, next); Z=(r1^2-c)/y;
    if(denominator(Z)!=1 || Z%2==0 || gcd(c,Y)!=1 || gcd(c,Z)!=1, next);
    n++;
    r=if(side==0, rs_close(Y, Z, c, c, 10), rs_close(Z, Y, c, c, 10));
    if(r[1]=="open", opn++, if(r[1]!="HIT" || !vecsearch(vecsort(r[4]),y), missed++; print("MISSED ",[Y,Z,c,y]), if(r[2][1]==1, viaA++, viaB++))));
  print("(c) planted at real size: ",n,"  open ",opn,"  found through side 1: ",viaA,"  side 2: ",viaB,"  missed ",missed); }
quit
