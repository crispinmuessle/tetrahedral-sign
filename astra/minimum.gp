\\ Exhaustive Minkowski bound. See README.md. No class groups in this check.
limit=60000; found=Map();
search()={
  my(f,h,I,J,disc,b0,c0,d0,num=0);
  for(a=-2,0,
    for(b=-20,1,
      for(c=-195,195,
        b0=b^2-3*a*c;
        c0=9*a*b*c-27*c^2-2*b^3;
        d0=72*b-27*a^2;
        for(d=-100,100,
          if(!d,next);
          I=12*d+b0;
          if(I<=0,next);
          J=d0*d+c0; disc=(4*I^3-J^2)\27;
          if(disc<=0 || !issquare(disc),next);
          f=x^4+a*x^3+b*x^2+c*x+d;
          if(disc!=poldisc(f),error("discriminant"));
          if(polsturm(f)!=4 || !polisirreducible(f) || polgalois(f)[1]!=12,next);
          h=nfdisc(f);
          if(h<=limit,num++;mapput(found,polredabs(f),h))
        )
      )
    )
  );
  print("polynomials ",num,"  fields ",Mat(found))
}
search()
