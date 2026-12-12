default(parisizemax, 2*10^9);
read("k9_check.gp");
foreach([25000, 47500], i, W=famline("prod/fam2_k9.txt",i); t=getabstime(); print("II fam=",i," cnt=",chk2(W)," ms=",getabstime()-t));
foreach([65305, 117549], i, W=famline("prod/fam3_k9.txt",i); t=getabstime(); print("III fam=",i," cnt=",chk3(W)," ms=",getabstime()-t));
