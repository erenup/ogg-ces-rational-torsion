\\ SCREENING ONLY (floating point). Branch points of X_0(65) -> X_0^+(65) = 65a1.
\\ B = sum of the images of the 8 fixed points of w_65 (CM, discriminant -260). B - 8*(cusp) = m*G + torsion.
\\ If m were odd, the class [R - 4(oo) - 4(0)] in J_0(65)(Q) would push forward to an odd multiple of G.
default(realprecision, 60);
E=ellinit([1,0,0,-1,0]);
an=ellan(E,20000);
phi(z)={my(q=exp(2*Pi*I*z),s=0.,qn=1.); for(n=1,20000, qn*=q; s+=an[n]/n*qn; if(abs(qn)<1e-70,break)); s};
N=65;
{cands=List();
for(bb=-8,8, my(M0=N*bb^2+1); fordiv(M0,a, if(a<=24, listput(cands,[a,bb]))));}
print(#cands," candidate fixed points tau=(-b+i/sqrt(65))/a");
\\ the map X_0(65) -> E is injective on the fixed points of w_65: use the image point as key
{pts=List(); keys=List();
for(i=1,#cands, my(a=cands[i][1],bb=cands[i][2],tau=(-bb+I/sqrt(N))/a, v=phi(tau), Q=ellztopoint(E,v), new=1);
  for(k=1,#keys, if(abs(keys[k][1]-Q[1])<1e-25*max(1,abs(Q[1])) && abs(keys[k][2]-Q[2])<1e-25*max(1,abs(Q[2])), new=0; break));
  if(new, listput(keys,Q); listput(pts,[a,bb,tau,v])));}
print(#pts," distinct image points found (expected 8 = h(-260))");
{S=0.; for(i=1,#pts, S+=pts[i][4]; print("tau=(",-pts[i][2],"+i/sqrt65)/",pts[i][1],"   x(image) ~ ",precision(keys[i][1],12)));}
\\ minimal polynomial of the x-coordinates (should be in Z[x] up to scaling, degree 8)
pol=real(prod(i=1,#keys, 'x-keys[i][1])); print("prod (x - x_i) ~ ",precision(pol,12));
P=ellztopoint(E,S);
print("sum of phi over the 8 points -> point ~ ",precision(P,25));
Pr=[bestappr(real(P[1]),10^15),bestappr(real(P[2]),10^15)];
print("rational candidate ",Pr," on curve ",ellisoncurve(E,Pr));
G=[-1,1]; T=[0,0];
{for(n=-40,40, for(e=0,1, my(Q=ellmul(E,G,n)); if(e, Q=elladd(E,Q,T)); if(Q==Pr, print("B - 8*cusp = ",n,"*G + ",e,"*T ;  m even: ",n%2==0))));}
if(ellisoncurve(E,Pr), print("height ratio ",precision(ellheight(E,Pr)/ellheight(E,G),15)));
