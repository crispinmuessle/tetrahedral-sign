\\ PARI/GP 2.17.2. Class group certification is separate from the census.
check(f,w)={
  my(A=nfinit(f),Q=rnfequation(A,x^2-w),N=nfinit(nfsplitting(Q)));
  print("quartic ",f,"  index ",A.index,"  disc ",A.disc);
  print("radicand ",lift(w),"  octic ",Q);
  print("reduced ",polredabs(Q),"  octic disc ",nfdisc(Q));
  print("relative discriminant norm ",idealnorm(A,rnfdisc(A,x^2-w)[1]));
  print("closure group ",galoisidentify(galoisinit(N)),"  signature ",N.sign,"  disc ",factor(N.disc));
  if(galoisidentify(galoisinit(N))!=[24,3],error("wrong closure"));
}
classes(f)={
  my(B=bnfinit(f,1));
  if(!bnfcertify(B),error("class certification failed"));
  print(f,"  class group ",B.cyc,"  narrow ",bnrinit(B,[1,vector(poldegree(f),i,1)]).cyc);
}
f=y^4-y^3-7*y^2+2*y+9;t=Mod(y,f);check(f,t^2-8);
print("norms ",apply(norm,[7-2*t,t^2-5*t-7,t^3-6*t-2,-t^2+4*t+8]));
print("unit identity ",(8-t^2)==(t+2)*(t^3-3*t^2-2*t+7)^2);
P=x^3+x^2-54*x-169;R=nfsplitting(f);
print("cubic disc ",nfdisc(P),"  contained in M ",nfisincl(P,R,1)!=0,"  M ",galoisidentify(galoisinit(R)),"  disc ",factor(nfdisc(R)));
classes(P);classes(f);
f=y^4-7*y^2-3*y+1;t=Mod(y,f);check(f,t^2-8);check(f,3/(8-t^2));classes(f);
print("resolvent ",nfresolvent(f),"  disc ",nfdisc(nfresolvent(f)));
print("examples ",[norm(1+t+t^2+2*t^3),norm(1+t-3*t^2)]);
print("small totally real A4 quartics ",apply(nfdisc,nflist("A4",[1,60000],0)));
