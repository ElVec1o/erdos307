\\ rs_run.gp : root search on all cores of FILE.  Variables: FILE, SECS, CERT, OPEN.
\\ Appends one line [index, core, status, certificate, cand] to CERT for every closed core, the core itself to OPEN
\\ otherwise (HIT included), and prints a DONE line.  CERT/OPEN must not exist before (the driver uses .part files).
read("rs.gp");
{ my(V=readvec(FILE), n=#V, I0=1, I1=#V, cnt=Map(), cands=0, nh=0, t0=getwalltime(), K);
  for(i=I0,I1, my(r=rs_core(V[i], SECS));
    mapput(cnt, r[1], if(mapisdefined(cnt,r[1]), mapget(cnt,r[1]), 0)+1); cands+=r[3];
    if(r[1]=="HIT", nh++; print("HIT core ",i," ",V[i]," y=",r[4]));
    if(r[1]=="wit" || r[1]=="A" || r[1]=="B", write(CERT, [i, V[i], r[1], r[2], r[3]]), write(OPEN, V[i])));
  K=Vec(cnt);
  my(g(s)=if(mapisdefined(cnt,s),mapget(cnt,s),0));
  print("DONE cores [",I0,", ",I1,"] of ",n," SECS ",SECS,"  wit ",g("wit")," A ",g("A")," B ",g("B")," open ",g("open")," HIT ",nh,"  candidates ",cands,"  wall ",(getwalltime()-t0)\1000,"s"); }
quit
