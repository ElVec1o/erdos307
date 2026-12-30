\\ exact179.gp : exact big-integer check of the dump lines of one bandscan30 result (the test of branch173/band/exact_fn.gp).
\\ Prefix: IN (the job input; line 1 = "59 p1 .. p59"), RES (the result file).  Mask bit k-1 <-> W[k].  Opposite: u = (N'D + D'^2)/Delta
\\ integral; same side A: D | N', D^2 | Delta, (Delta/D^2)^2 - 4 N'/D a square; B mirrored.  SURV / SAMESURV lines are counted as surv
\\ (each must be examined by hand: the unit fails on surv > 0 or hit > 0).  Prints "EXACT opp X sameA Y sameB Z hits H surv S".
{ my(l1 = eval(Str("[", strjoin(strsplit(readstr(IN)[1], " "), ","), "]")), W = l1[2..#l1], n = #W, L = readstr(RES), no = 0, sa = 0, sb = 0, hit = 0, surv = 0);
  if(n != 59 || l1[1] != 59, error("W"));
  foreach(L, s, my(t = strsplit(s, " "), typ, m, h = t[1]);
   if(h == "SURV" || h == "SAMESURV", surv++; print("SURVLINE ", s); next);
   if(h == "NOFLOAT", typ = 0; m = eval(t[3]), if(h == "SAMENOFLOAT", typ = if(t[2] == "A", 1, 2); m = eval(t[4]), next));
   my(D = 1, Dp = 1, N = 0, Np = 0);
   for(k = 1, n, if(bittest(m, k-1), D *= W[k], Dp *= W[k]));
   for(k = 1, n, if(bittest(m, k-1), N += D/W[k], Np += Dp/W[k]));
   my(De = D*Dp - N*Np);
   if(typ == 0, no++; if(De > 0 && (Np*D + Dp^2) % De == 0, hit++; print("HIT opp mask ", m)),
    typ == 1, sa++; if(Np % D == 0 && De % (D^2) == 0, my(P = Np/D, S = De/D^2); if(issquare(S^2 - 4*P), hit++; print("HIT sameA mask ", m))),
    sb++; if(N % Dp == 0 && De % (Dp^2) == 0, my(P = N/Dp, S = De/Dp^2); if(issquare(S^2 - 4*P), hit++; print("HIT sameB mask ", m)))));
  print("EXACT opp ", no, " sameA ", sa, " sameB ", sb, " hits ", hit, " surv ", surv); }
quit;
