"""S-wave projection over both pair directions of sqrt((M+m)^2 - W^2) at E = 1.5, spectators back to back, s = s'.
Predicted leading non-analytic term (s - sigma*)^(5/2): the fourth derivative scales as (s - sigma*)^(-3/2)."""
import numpy as np
m,M,E=.2,1.,1.5; thr=(M+m)**2
def geo(s):
    Q0=(E*E+s-m*m)/(2*E); U0=Q0/np.sqrt(s); u=np.sqrt(U0*U0-1); e3=(s+m*m-M*M)/(2*np.sqrt(s)); k=np.sqrt(m*m-e3*e3); return U0,u,e3,k
def W2(s,x,y,c):  # x=n.p, y=n'.p, c=cos(relative azimuth)
    U0,u,e3,k=geo(s); T=np.sqrt((1-x*x)*(1-y*y))*c
    # v=(-u x, U0 x p + perp), U=(U0,-u p); v'=(u y, U0 y p + perp'), U'=(U0,u p)
    UU=U0*U0+u*u; vv=-u*u*x*y-U0*U0*x*y-T; Uv_=U0*u*y+u*U0*y; Upv=-u*U0*x-u*U0*x
    rr=e3*e3*UU-k*k*vv+1j*e3*k*(Uv_+Upv); r0=2*e3*U0+1j*k*(-u*x+u*y)
    return E*E-2*E*r0+2*m*m+2*rr
# checks against the closed form f and against its being the maximum
f=lambda s:(lambda g:E*E-4*E*g[2]*g[0]+4*m*m*g[0]**2)(geo(s))
from scipy.optimize import brentq
ss=brentq(lambda s:f(s)-thr,1.2,1.43); print("sigma*",ss,"W2(crit)-f",W2(1.3,1.,1.,1.)-f(1.3), W2(1.3,-1.,-1.,1.)-f(1.3))
r=np.random.default_rng(0);X=r.uniform(-1,1,(3,400000));print("max ReW2-f",(W2(1.3,*X).real-f(1.3)).max())
xa,wa=np.polynomial.legendre.leggauss(200); t=(xa+1)/2; wt=wa/2
# nodes concentrated at |x| = 1
nod=np.r_[1-t**3,-(1-t**3)]; wn=np.r_[3*t**2*wt,3*t**2*wt]
ph=(xa+1)/2*np.pi; ph=np.pi*t**2; wph=np.pi*2*t*wt/np.pi
def F(s):
    tot=0
    for c,w in zip(np.cos(ph),wph): tot+=w*(wn[:,None]*wn[None,:]*np.sqrt(thr-W2(s,nod[:,None],nod[None,:],c)+0j)).sum()/4
    return tot
prev=None
for d in (3.2e-2,1.6e-2,8e-3,4e-3,2e-3,1e-3):
    h=d/8; s0=ss+d; v=[F(s0+j*h) for j in(-3,-2,-1,0,1,2,3)]
    d3=(v[5]-2*v[4]+2*v[2]-v[1])/(2*h**3); d4=(v[1]-4*v[2]+6*v[3]-4*v[4]+v[5])/h**4
    print(f"d={d:.0e} F'''={d3:.5g} F''''={d4:.5g}", "" if prev is None else f"local exponent of F'''' = {np.log2(abs(d4)/abs(prev)):.3f}"); prev=d4
