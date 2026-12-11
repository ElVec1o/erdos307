\\ pc_lib.gp : INDEPENDENT checker of the primality certificates in primecert/pc_<k>.txt.
\\ Uses only integer and Mod arithmetic (+ - * \ % gcd, Mod powering and inversion, sqrtint): no isprime,
\\ ispseudoprime, primecert, primecertisvalid, factor, sqrt(Mod), znprimroot or any other PARI primality routine,
\\ and no eval of file contents other than digit strings.
\\
\\ File format (plain text, one block per certified prime; blank lines ignored):
\\   P <p>                       starts a block; the pending queue is [p]
\\   E <t> <s> <a4> <x> <y>       ECPP step (Goldwasser-Kilian / Atkin-Morain) for the queue head N
\\   L <g> <r_1> ... <r_k>        Lucas (Pratt) step for the queue head n
\\ Before each line, and at the end of the block, every queue head n < 2^32 is removed after trial division by the
\\ primes below 2^16 (own sieve of Eratosthenes).  A step applies to the head N >= 2^32, removes it and appends:
\\   E : q = (N + 1 - t)/s.  Checked: gcd(N,6) = 1, s >= 1, s | N+1-t, q > (floor(N^(1/4)) + 2)^2,
\\       b = y^2 - x^3 - a4 x mod N, gcd(4 a4^3 + 27 b^2, N) = 1, Q = [s](x,y) != O and [q]Q = O, both computed with
\\       affine formulas mod N in which every inversion must be of a unit (else the step is rejected).
\\       Then N is prime if q is: for a prime l | N with l <= sqrt(N), reduction mod l is a valid computation on the
\\       elliptic curve over F_l, Q mod l has order q, so q <= #E(F_l) <= (sqrt(l)+1)^2 <= (N^(1/4)+1)^2 < q.
\\       Appends q.
\\   L : r_i distinct, n - 1 = prod r_i^(e_i) with e_i >= 1 (checked by division), g^(n-1) = 1 and
\\       g^((n-1)/r_i) != 1 mod n for every i: g has order n-1, so n is prime if the r_i are.  Appends the r_i.
\\ A block is valid when its queue is empty at its end; then p is proven prime.

PC_TD = 2^32;
pc_sieve(B) = { my(c=vectorsmall(B,i,1), L=List()); c[1]=0;
  for(i=2,B, if(c[i], listput(L,i); forstep(j=i*i,B,i, c[j]=0))); Vec(L); }
PC_SP = pc_sieve(2^16);
if(type(PC_SP)!="t_VEC" || #PC_SP!=6542 || PC_SP[#PC_SP]!=65521, error("sieve"));
\\ trial division for 2 <= n < 2^32 (sqrt(n) < 2^16)
pc_td(n) = { if(n<2 || n>=PC_TD || type(PC_SP)!="t_VEC", error("pc_td range"));
  for(i=1,#PC_SP, my(p=PC_SP[i]); if(p*p>n, break); if(n%p==0, return(n==p))); 1; }
pc_inv(u,N) = { u%=N; if(gcd(u,N)!=1, error("non-invertible")); lift(Mod(u,N)^-1); }
\\ points: 0 = O, [x,y] affine, 0 <= x,y < N
pc_dbl(P,a,N) = { my(x,y,l,x3); if(P===0, return(0)); x=P[1]; y=P[2];
  if(y==0, return(0));
  l=(3*x^2+a)*pc_inv(2*y,N)%N; x3=(l^2-2*x)%N; [x3, (l*(x-x3)-y)%N]; }
pc_add(P1,P2,a,N) = { my(l,x3);
  if(P1===0, return(P2)); if(P2===0, return(P1));
  if(P1[1]==P2[1],
    if((P1[2]+P2[2])%N==0, return(0));
    if(P1[2]==P2[2], return(pc_dbl(P1,a,N)));
    error("degenerate addition"));
  l=(P2[2]-P1[2])*pc_inv(P2[1]-P1[1],N)%N; x3=(l^2-P1[1]-P2[1])%N; [x3, (l*(P1[1]-x3)-P1[2])%N]; }
pc_mul(k,P,a,N) = { my(R=0, b=binary(k)); if(k<1, error("k<1"));
  for(i=1,#b, R=pc_dbl(R,a,N); if(b[i], R=pc_add(R,P,a,N))); R; }
\\ one ECPP step; returns q
pc_ecpp(N,t,s,a,x,y) = { my(m=N+1-t, q, r=sqrtint(sqrtint(N)), b, P, Q);
  if(N<PC_TD || gcd(N,6)!=1, error("E: N"));
  if(s<1 || m%s, error("E: s")); q=m/s;
  if(q<=(r+2)^2, error("E: q too small"));
  a%=N; x%=N; y%=N; b=(y^2-x^3-a*x)%N;
  if(gcd(4*a^3+27*b^2,N)!=1, error("E: singular"));
  P=[x,y]; Q=pc_mul(s,P,a,N); if(Q===0, error("E: sP = O"));
  if(!(pc_mul(q,Q,a,N)===0), error("E: qQ != O"));
  q; }
\\ one Lucas step; returns the list of r_i
pc_lucas(n,g,R) = { my(m=n-1, e);
  if(n<PC_TD || #Set(R)!=#R, error("L: n or repeated r"));
  foreach(R, r, if(r<2, error("L: r")); e=0; while(m%r==0, m/=r; e++); if(e==0, error("L: r does not divide")));
  if(m!=1, error("L: n-1 not completely factored"));
  if(Mod(g,n)^(n-1)!=1, error("L: Fermat"));
  foreach(R, r, if(Mod(g,n)^((n-1)/r)==1, error("L: order")));
  R; }
\\ token -> integer (digits with optional leading '-')
pc_int(s) = { my(v=Vecsmall(s), i0=1+(v[1]==45));
  if(#v<i0 || #v>2000, error("token")); for(i=i0,#v, if(v[i]<48 || v[i]>57, error("token")));
  eval(s); }
pc_tok(l) = { my(T=strsplit(l," ")); select(z->z!="",T); }
\\ remove the heads < 2^32 of the queue after trial division
pc_flush(qu) = { while(#qu && qu[1]<PC_TD, if(!pc_td(qu[1]), error("trial division: composite")); listpop(qu,1)); qu; }
\\ one block (vector of token vectors, the first is ["P", p]); returns [p, #E, #L] or an error
pc_block(B) = { my(p=pc_int(B[1][2]), qu=List([p]), ne=0, nl=0);
  if(#B[1]!=2 || p<2, error("P line"));
  for(i=2,#B, my(T=B[i], v, n);
    qu=pc_flush(qu); if(#qu==0, error("line without pending number"));
    n=qu[1]; v=vector(#T-1,j,pc_int(T[j+1]));
    if(T[1]=="E", if(#v!=5, error("E arity")); listput(qu, pc_ecpp(n,v[1],v[2],v[3],v[4],v[5])); ne++,
       T[1]=="L", if(#v<2, error("L arity")); foreach(pc_lucas(n,v[1],v[2..#v]), r, listput(qu,r)); nl++,
       error("unknown line"));
    listpop(qu,1));
  qu=pc_flush(qu); if(#qu, error("queue not empty at end of block"));
  [p, ne, nl]; }
\\ check one file; returns [Set of proven primes, blocks, E steps, L steps, problems].  A failing block is reported
\\ and its prime is not proven.
pc_check_file(f) = { my(Ls=readstr(f), out=List(), nb=0, ne=0, nl=0, bad=0, B=List());
  for(i=1,#Ls+1, my(T=if(i<=#Ls, pc_tok(Ls[i]), ["P"]));
    if(#T==0, next);
    if(T[1]=="P",
      if(#B, nb++; my(r); iferr(r=pc_block(Vec(B)); listput(out,r[1]); ne+=r[2]; nl+=r[3],
                                E, bad++; print("PROBLEM block ",B[1]," : ",E)));
      B=List([T]),
      if(#B==0, bad++; print("PROBLEM line before any P"), listput(B,T))));
  [Set(out), nb, ne, nl, bad]; }
