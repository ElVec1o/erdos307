default(realprecision,100);
go(f)={my(t,Wv,S,r1,T,xh);t=strsplit(readstr(Str("primes",f,".txt"))[1]," ");Wv=vector(59,i,eval(t[i]));S=sum(i=1,59,1/Wv[i]);r1=(S-sqrt(S^2-4))/2;
 T=floor(r1*2^110); xh=floor(r1*2^100); print("W",f," ",xh*1024-59," ",T," | calib ",(xh-10^13)*1024," ",xh*1024+1023," T-xh1024=",T-xh*1024);}
go(2);go(3);
