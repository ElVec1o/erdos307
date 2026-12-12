default(parisizemax, 2*10^9);
read("k9_check.gp");
W=famline("prod/fam2_k9.txt",0); t=getabstime(); print("II fam=0 cnt=",chk2(W)," ms=",getabstime()-t);
W=famline("prod/fam3_k9.txt",0); t=getabstime(); print("III fam=0 cnt=",chk3(W)," ms=",getabstime()-t);
