\\ Load this file in PARI/GP and call census(163,2,10^8) or census(61,2,10^8).
\\ For an optional CSV, give a fresh filepath as fourth argument. GP appends.
\\ No class groups are used. For each root r find a small generator of (p,t-r)
\\ by reducing the ideal lattice with its totally real trace pairing.
generator(p,r,f,D)={
  my(B=matid(4),V,n,T,bd);
  B[1,1]=p;
  for(j=2,4,B[1,j]=-lift(r^(j-1)));
  T=B~*D*B; B=B*qflllgram(T); T=B~*D*B;
  for(j=1,4,
    n=norm(Mod(Polrev(B[,j],y),f));
    if(abs(n)==p,return(B[,j]))
  );
  bd=ceil(8*sqrt(p));
  while(1,
    V=B*qfminim(T,bd)[3];
    for(j=1,#V,
      n=norm(Mod(Polrev(V[,j],y),f));
      if(abs(n)==p,return(V[,j]))
    );
    bd*=2
  )
}
census(m,lo,hi,out="")={
  my(f,t,D,R,h,v,n,z,u,a=0,b=0);
  if(m!=61 && m!=163,error("choose 61 or 163"));
  f=if(m==163,y^4-y^3-7*y^2+2*y+9,y^4-7*y^2-3*y+1);
  t=Mod(y,f);D=matrix(4,4,i,j,trace(t^(i+j-2)));
  if(out!="",write(out,"p,sign,r,a,b,c,d"));
  forprime(p=lo,hi,
    \\ A necessary condition for splitting in the cyclic cubic resolvent.
    if(lift(Mod(p,m)^((m-1)/3))!=1,next);
    R=polrootsmod(f,p);if(#R!=4,next);
    for(i=1,4,
      h=kronecker(lift(if(m==163,R[i]^2-8,R[i]^3+3*R[i]^2+R[i])),p);
      if(i==1,z=h);
      v=generator(p,R[i],f,D);
      n=norm(Mod(Polrev(v,y),f));
      u=if(m==163,sign(n),kronecker((v[1]-v[3])^2+(v[2]-v[4])^2,3));
      if(abs(n)!=p || z!=h || u!=z || !z,error([p,i,h,z,n,v]));
      if(m==61 && kronecker(lift(R[i]^2-8),p)!=sign(n)*z,error("complex twist"));
      if(i==1 && out!="",write(out,p,",",z,",",lift(R[i]),",",v[1],",",v[2],",",v[3],",",v[4]))
    );
    if(z==1,a++,b++)
  );
  print([m,lo,hi,a,b])
}
