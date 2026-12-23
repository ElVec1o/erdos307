default(realprecision,90);
go(f)={my(L,t,Wv,S,ww,xhi,r1);
 L=readstr(Str("in2/",f,"_0.txt")); t=strsplit(L[1]," "); Wv=vector(59,i,eval(t[i+1]));
 S=sum(i=1,59,1/Wv[i]); ww=strsplit(L[3]," "); xhi=eval(ww[2]);
 print(f," S>2 ",S>2," F(xhi)>0 ",(xhi/2^100)^2-S*(xhi/2^100)+1>0," F(xhi+1)<0 ",((xhi+1)/2^100)^2-S*((xhi+1)/2^100)+1<0," xhi ",xhi);
 r1=(S-sqrt(S^2-4))/2; print("  frac(r1 2^100)=",frac(r1*2^100)," xhi==floor ",floor(r1*2^100)==xhi);
 print("  r1line ",strsplit(L[4]," ")[1]==Str(xhi)," sigma line ",strsplit(L[4]," ")[3]==Str(round(S*2^100)));}
go("W2");go("W3");
