import mpmath as mp
mp.mp.dps=40
pi=mp.pi
lo=mp.mpf(1)/4; hi=mp.mpf(1)/3; center=(lo+hi)/2; half=(hi-lo)/2
points=[-10,-2,-1,0,lo,center,hi,1,2,10]
def phi(x): return mp.exp(-x*x/2)/mp.sqrt(2*pi)
def g(x,v):
 z=(x-center)/half
 chi=mp.exp(1-1/(1-z*z)) if abs(z)<1 else 0
 return mp.sin(pi*x)*(1+(10*chi if v==2 else 0))
def calculate(v):
 def w(x): return phi(x)/mp.sqrt(1+g(x,v)**2)
 def n(x): return w(x)*mp.erf(mp.mpf('0.5')*mp.sqrt(1+g(x,v)**2)/mp.sqrt(2))
 return mp.fsum(mp.quad(w,[x,y]) for x,y in zip(points[:-1],points[1:])), mp.fsum(mp.quad(n,[x,y]) for x,y in zip(points[:-1],points[1:]))
A1,N1=calculate(1); A2,N2=calculate(2)
for k,v in [('A1',A1),('A2',A2),('N1',N1),('N2',N2),('P1',N1/A1),('P2',N2/A2),('P2-P1',N2/A2-N1/A1),('tail',mp.erfc(10/mp.sqrt(2)))]: print(k,mp.nstr(v,35))
