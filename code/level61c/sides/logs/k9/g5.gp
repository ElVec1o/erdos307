A=[2,3,7,61,227,269,1033,1201]; x=sum(i=1,#A,1/A[i]); z=Mod(0,1);
forprime(q=2,167, if(setsearch(Set(A),q),next); z=chinese(z,Mod(1/(q-x),q^2)));
z0=lift(z); M=z.mod; print("z0=",z0," log2(z0/M)=",log(z0*1./M)/log(2)," isprime=",isprime(z0)," Mod(2,z0)^(z0-1)==1: ",Mod(2,z0)^(z0-1)==1, " factor-small=",factor(z0,10^6)[1,]);
