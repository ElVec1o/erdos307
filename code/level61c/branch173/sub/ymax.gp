default(realprecision,60);
v=readstr("out6400"); n=#v; mx=0; cnt=0;
for(i=1,n, my(P=eval(v[i])); my(S=sum(j=1,#P,1/P[j])); my(d=2-S); my(ym=1/d); if(ym>mx,mx=ym); if(ym>2e12,cnt++); if(i<=8||i>n-3, print(i," ",#P," ymax=",ceil(ym)," ",P[#P-5..#P])));
print("n=",n," ymax max=",ceil(mx)," cores with ymax>2e12: ",cnt);
