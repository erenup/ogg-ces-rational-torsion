\\ SCREENING ONLY (floating point). The CM point of discriminant -4 on X_0^+(65) = 65a1:
\\ is it an odd multiple of a generator modulo torsion?
default(realprecision, 60);
E=ellinit([1,0,0,-1,0]);   \\ 65a1: y^2 + xy = x^3 - x
print("conductor ",ellglobalred(E)[1]," torsion ",elltors(E));
an=ellan(E,6000);
phi(z)={my(q=exp(2*Pi*I*z),s=0.,qn=1.); for(n=1,6000, qn*=q; s+=an[n]/n*qn); s};
N=65;
xs=[]; for(x=1,N-1, if((x^2+1)%N==0, xs=concat(xs,[x])));
print("roots of -1 mod 65: ",xs);
\\ modular parametrisation: z -> point with elliptic logarithm phi(z) w.r.t. the Neron lattice (Manin constant 1)
pts=vector(#xs,k, ellztopoint(E, phi((xs[k]+I)/N)));
for(k=1,#xs, print("x=",xs[k]," phi=",precision(phi((xs[k]+I)/N),20)," point ~ ",precision(pts[k],25)));
\\ rational candidates
rp=vector(#xs,k, [bestappr(real(pts[k][1]),10^12), bestappr(real(pts[k][2]),10^12)]);
for(k=1,#xs, print("x=",xs[k]," rational candidate ",rp[k]," on curve: ",ellisoncurve(E,rp[k])," imag parts ",precision(imag(pts[k][1]),5)));
\\ generator of E(Q)/2E(Q) modulo torsion from a 2-descent (ellrank): G is not in 2E(Q) + torsion
R=ellrank(E); print("ellrank: ",R);
G=R[4][1]; T=elltors(E)[3][1];
for(k=1,#xs, if(ellisoncurve(E,rp[k]), for(n=-6,6, for(e=0,1, Q=ellmul(E,G,n); if(e, Q=elladd(E,Q,T)); if(Q==rp[k], print("x=",xs[k],"  CM point = ",n,"*G + ",e,"*T   (n odd: ",n%2==1,")"))))));
