"""Tree-level chiral estimate of the vertex N pi -> r' + [N pi] of note.md, section 2, at the singular point W^2=(M+m)^2, s=s_c.
p pi+ -> pi+(r') + (p pi0 or n pi+), units M_N=1, M_pi=0.2; amplitudes are multiplied by F^3.
Leading order: gA*a1 + gA^3*a3. Next order: one c1..c4 insertion (gA*c_i). All pions are treated as incoming, (momentum, isospin).
b: field redefinition pi -> pi(1+b pi^2/F^2); the full on-shell amplitude must not depend on it."""
import itertools
import numpy as np
from scipy.optimize import brentq
from check_path import pion, W2, sq
M, m = 1.0, 0.2
I2=np.eye(2); s=[np.array(x,complex) for x in ([[0,1],[1,0]],[[0,-1j],[1j,0]],[[1,0],[0,-1]])]
g0=np.kron(np.diag([1,-1]),I2).astype(complex); gs=[np.kron(np.array([[0,1],[-1,0]]),x) for x in s]
g5=np.kron(np.array([[0,1],[1,0]]),I2).astype(complex); E4=np.eye(4)
sl=lambda p: p[0]*g0-sum(p[i+1]*gs[i] for i in range(3))
dot=lambda a,b: a[0]*b[0]-a[1:]@b[1:]
D=lambda X,T: np.kron(X,T)                      # Dirac x isospin
tau=lambda e: sum(e[i]*s[i] for i in range(3))
prop=lambda p: D((sl(p)+M*E4)/(dot(p,p)-M*M),I2)  # the propagator is i*prop
perm3=list(itertools.permutations(range(3))); perm4=list(itertools.permutations(range(4)))

# Vertices are i*L with d_mu pi -> -i q_mu
def ax(q,e): return 1j*(-.5)*D(sl(-1j*q)@g5,tau(e))
def wt(a,b):
    return sum(1j*(-.25)*D(sl(-1j*y[0]),tau(np.cross(x[1],y[1]))) for x,y in ((a,b),(b,a)))
def ci(a,b,p,pp,c):
    (q,e),(k,f)=a,b; c1,c2,c3,c4=c; ee=e@f
    v=-4*c1*m*m*ee-2*c3*dot(q,k)*ee-c2*ee*(dot(q,p)*dot(k,p)+dot(q,pp)*dot(k,pp))/M**2
    out=D(v*E4,I2)
    for x,y in ((a,b),(b,a)): out=out+(-.5j*c4)*(-1)*D(sl(x[0])@sl(y[0]),tau(np.cross(x[1],y[1])))
    return 1j*out
def ax3(P,b):
    t=0
    for i,j,k in perm3:
        (_,a),(_,c),(q,e)=P[i],P[j],P[k]; Q=sum(x[0] for x in P)
        t=t+1j*(-1/12)*D(sl(-1j*q)@g5, tau(a)*(c@e)-tau(e)*(a@c))+1j*(-.5*b)*D(sl(-1j*Q)@g5,tau(a)*(c@e))
    return t
def v4(P,b):
    t=0
    for i,j,k,l in perm4:
        (q1,a),(q2,c),(q3,d),(q4,f)=P[i],P[j],P[k],P[l]
        A=(a@c)*(d@f)
        t+=A*(-dot(q2,q4)*(1/6+2*b) + dot(q3,q4)*(1/6-b) + m*m/24-b*m*m)
    return 1j*t
def tree(p,P,gA,b=0.,c=None,irr=None):
    """Amputated 8x8 matrices: total, gA*F^3 part, gA^3*F^3 part. irr=(i,j): labels of the two outgoing pions. It drops the
    diagrams in which one of them is emitted last from a nucleon line: cutting that line leaves N pi plus the passing pion r."""
    lin=np.zeros((8,8),complex); cub=lin.copy(); cc=lin.copy()
    bad=lambda last: irr is not None and len(last)==1 and last[0] in irr
    for o in perm3:
        if bad([o[2]]): continue
        p1=p+P[o[0]][0]; p2=p1+P[o[1]][0]
        cub+=ax(*P[o[2]])@(1j*prop(p2))@ax(*P[o[1]])@(1j*prop(p1))@ax(*P[o[0]])
    pf=p+sum(x[0] for x in P)
    for k in range(3):
        i,j=[x for x in range(3) if x!=k]
        q=p+P[i][0]+P[j][0]; r=p+P[k][0]
        if not bad([k]):
            lin+=ax(*P[k])@(1j*prop(q))@wt(P[i],P[j])
            if c: cc+=ax(*P[k])@(1j*prop(q))@ci(P[i],P[j],p,q,c)
        lin+=wt(P[i],P[j])@(1j*prop(r))@ax(*P[k])
        if c: cc+=ci(P[i],P[j],r,pf,c)@(1j*prop(r))@ax(*P[k])
    Q=sum(x[0] for x in P)                       # pion pole
    for n in range(3):
        e=np.eye(3)[n]
        lin+=ax(Q,e)*(1j/(dot(Q,Q)-m*m))*v4(P+[(-Q,e)],b)
    lin+=ax3(P,b)
    return (gA*(lin+cc)+gA**3*cub)/1j, lin/1j, cub/1j
def lsm(p,P):
    """Same theory at gA=1 in pseudoscalar form: L = -M psibar (sqrt(1-pi^2/F^2) + i g5 tau.pi/F) psi, sigma-gauge pion terms.
    Its pion field has the opposite sign, so the 3-pion amplitude is minus the other one."""
    v1=lambda e: 1j*(-1j)*M*D(g5,tau(e)); v2=lambda a,b: 1j*M*(a@b)*np.eye(8)
    t=np.zeros((8,8),complex)
    for o in perm3:
        p1=p+P[o[0]][0]; p2=p1+P[o[1]][0]
        t+=v1(P[o[2]][1])@(1j*prop(p2))@v1(P[o[1]][1])@(1j*prop(p1))@v1(P[o[0]][1])
    for k in range(3):
        i,j=[x for x in range(3) if x!=k]
        t+=v1(P[k][1])@(1j*prop(p+P[i][0]+P[j][0]))@v2(P[i][1],P[j][1])+v2(P[i][1],P[j][1])@(1j*prop(p+P[k][0]))@v1(P[k][1])
    Q=sum(x[0] for x in P)
    for n in range(3):
        e=np.eye(3)[n]; R=P+[(-Q,e)]; v=0
        for i,j,k,l in perm4:
            v+=(R[i][1]@R[j][1])*(R[k][1]@R[l][1])*(-.5*dot(R[j][0],R[l][0])-m*m/8)
        t+=v1(e)*(1j/(dot(Q,Q)-m*m))*1j*v
    return t/1j
def u(p):                                        # 4x2, analytic in p
    n=np.sqrt(p[0]+M+0j); return np.vstack([n*I2, sum(p[i+1]*s[i] for i in range(3))/n])
def ubar(p):                                     # analytic conjugate
    n=np.sqrt(p[0]+M+0j); return np.hstack([n*I2, sum(p[i+1]*s[i] for i in range(3))/n])@g0
ep=np.array([1,1j,0])/2**.5; e0=np.array([0,0,1.+0j])
def el(T,p,pf,iso): # final nucleon iso 0=p, 1=n; initial p
    t=T.reshape(4,2,4,2)[:,iso,:,0]; return ubar(pf)@t@u(p)

def crossing(E,sym):
    f=lambda x: W2(E,x,sym)-(M+m)**2
    g=np.linspace((E-m)**2,1.0404,4001); v=np.array([f(x) for x in g]); i=np.argmax(v>0)
    sc=brentq(f,g[i],g[i-1],xtol=1e-15); return sc
def kinematics(E,sym):
    sc=crossing(E,sym); n=np.array([1.,0,0]) if sym else np.array([0,0,1.])
    r=pion(E,sc,1,n); rp=r if sym else pion(E,sc,-1,n)
    w=(E*E+m*m-sc)/(2*E); k=np.array([w,0,0,np.sqrt(w*w-m*m)]); Pt=np.array([E,0,0,0])
    pN=Pt-k-r; W=Pt-r-rp
    return sc,pN,k,rp,W*M/(M+m),W*m/(M+m)
CH=[("p pi0",0,e0.conj()),("n pi+",1,ep.conj())]
def amps(kin,gA=1.27,**kw):
    _,pN,k,rp,kN,l=kin; out=[]
    for _,iso,e in CH:
        P=[(k+0j,ep),(-rp,ep.conj()),(-l,e)]
        out.append([el(T,pN,kN,iso) for T in tree(pN,P,gA,**kw)])
    return out

def piN_check(c):
    """N pi -> N pi: Weinberg-Tomozawa and c_i vertices against
    D+ = (-4c1 m^2 + 2c2(nu^2 - t^2/16M^2) + c3(2m^2-t))/F^2,  A- = -c4(s-u)/(2F^2),  B- = (1+4 M c4)/(2F^2)   (nu = (s-u)/4M)."""
    q=np.array([.31,.1,.05,np.sqrt(.31**2-m*m-.0125)]); p=np.array([np.sqrt(1.09),.3,0,0])
    P=p+q; w=np.sqrt(dot(P,P)); n=np.array([.48,.6,.64])         # final state: pair rest frame, then boost
    e=(w*w+m*m-M*M)/(2*w); k=np.sqrt(e*e-m*m); U=P/w; bst=lambda a: np.r_[U[0]*a[0]+U[1:]@a[1:], a[1:]+U[1:]*(a[0]+U[1:]@a[1:]/(1+U[0]))]
    q2=bst(np.r_[e,k*n]); p2=P-q2; t=dot(q-q2,q-q2); su=dot(P,P)-dot(p-q2,p-q2); nu=su/(4*M); Q=(q+q2)/2; d=0
    for a in range(3):
        for bb in range(3):
            x,y=(q,np.eye(3)[a]),(-q2,np.eye(3)[bb]); V=((wt(x,y)+ci(x,y,p,p2,c))/1j).reshape(4,2,4,2)
            Ap=(-4*c[0]*m*m+2*c[1]*(nu**2-t*t/(16*M*M))+c[2]*(2*m*m-t))*(a==bb); com=(s[bb]@s[a]-s[a]@s[bb])/2
            F=D(Ap*E4,I2)+D(-c[3]*su/2*E4+(1+4*M*c[3])/2*sl(Q),com)
            d=max(d,np.abs(np.einsum('ia,abcd,cj->ibjd',ubar(p2),V-F.reshape(4,2,4,2),u(p))).max())
    return d

def root_coefficient(E,sym,kernel,gA=1.27):
    """Leading order. V2 V1 summed over the loop channels and spins (2x2 in the external spins), proportional to the coefficient of
    the square root at W^2=(M+m)^2, and sum |A|^2. V2 is N(kN) pi(l) + r -> N p pi+(k'), with k'=k (symmetric) or its parity image."""
    sc,pN,k,rp,kN,l=kinematics(E,sym); r=pion(E,sc,1,np.array([1.,0,0]) if sym else np.array([0,0,1.]))
    kp=k if sym else k*np.array([1,-1,-1,-1]); pf=np.array([E,0,0,0])-kp-rp; tot=0; norm=0
    for (_,iso,e),(A,_,_) in zip(CH,amps((sc,pN,k,rp,kN,l),gA,irr=(1,2) if kernel else None)):
        P=[(l,e.conj()),(r,ep),(-kp+0j,ep.conj())]; T=tree(kN,P,gA)[0]
        if kernel:                                    # drop the diagrams where one incoming pion is absorbed first
            for f in (0,1):
                o=[x for x in range(3) if x!=f]; q=kN+P[f][0]; X=gA*wt(P[o[0]],P[o[1]])
                for i,j in (o,o[::-1]): X=X+gA**3*ax(*P[j])@(1j*prop(q+P[i][0]))@ax(*P[i])
                T=T-X@(1j*prop(q))@ax(*P[f])/1j
        tot=tot+ubar(pf)@T.reshape(4,2,4,2)[:,0,:,iso]@u(kN)@A; norm+=np.linalg.norm(A)**2
    return tot,norm

if __name__=="__main__":
    from scipy.optimize import lsq_linear
    # NLO values of Hoferichter, Ruiz de Elvira, Kubis, Meissner, PRL 115, 192301 (2015), arXiv:1507.07552, in GeV^-1, times M_N=0.939 GeV
    c0=np.array([-.74,1.81,-3.61,2.17])*.939
    d1=d2=0
    for E,sy in itertools.product((1.27,1.4,1.55),(False,True)):
        kin=kinematics(E,sy); _,pN,k,rp,kN,l=kin
        assert np.abs(pN+k-rp-kN-l).max()<1e-12 and max(abs(dot(x,x)-y) for x,y in ((pN,1),(kN,1),(rp,m*m),(l,m*m),(k,m*m)))<1e-12
        A,B,G=amps(kin),amps(kin,b=.37),amps(kin,gA=1.)
        size=max(np.abs(x[0]).max() for x in A)
        d1=max(d1,max(np.abs(x[0]-y[0]).max() for x,y in zip(A,B))/size)
        d2=max(d2,max(np.abs(x[0]+el(lsm(pN,[(k+0j,ep),(-rp,ep.conj()),(-l,e)]),pN,kN,iso)).max() for x,(_,iso,e) in zip(G,CH))/size)
    print(f"checks (relative): field redefinition {d1:.0e}; pseudoscalar form at gA=1 {d2:.0e}; c_i vertices in pi N {piN_check(c0):.0e}")
    dev=max(abs(np.linalg.norm(t+n/2*np.eye(2)))/n for E in (1.27,1.4,1.55) for f in (True,False) for t,n in [root_coefficient(E,False,f)])
    print(f"opposite momenta: V2 V1 = -(sum |A|^2)/2 * identity, relative deviation {dev:.0e}")
    print("OPPOSITE MOMENTA. |A|F^3, norm over both channels and all spins. 'kernel': no N pi pi cut; 'full': all diagrams")
    print("LO: gA=1.27. worst LO /gA: gA^2 in [1,2.25]. worst c_i /gA: also each c_i in [0,2] times its value")
    print("E        kernel: LO  worst LO  worst c_i    full: LO  worst LO  worst c_i")
    rows=[]
    for E in np.r_[1.2553,np.arange(1.26,1.5975,.005),1.5999]:
        kin=kinematics(E,False); row=[E]
        for irr in ((1,2),None):
            A=amps(kin,irr=irr); vec=lambda j,X=A: np.concatenate([x[j].ravel() for x in X]); a1,a3=vec(1),vec(2); one=vec(0,amps(kin,gA=1.,irr=irr))
            V=[a3]+[vec(0,amps(kin,gA=1.,irr=irr,c=tuple(c0*np.eye(4)[i])))-one for i in range(4)]
            R=lambda v: np.r_[v.real,v.imag]
            mi=lambda C,lo,hi: np.sqrt(2*lsq_linear(np.array([R(v) for v in C]).T,-R(a1),(lo,hi)).cost)
            row+=[np.linalg.norm(1.27*a1+1.27**3*a3),mi(V[:1],[1],[2.25]),mi(V,[1]+[0]*4,[2.25]+[2]*4)]
        rows.append(row)
    rows=np.array(rows)
    for r in rows[[0,8,28,48,-1]]: print(f"{r[0]:.4f}  "+"  ".join(f"{x:9.4f}" for x in r[1:]))
    print("minimum ","  ".join(f"{x:9.4f}" for x in rows[:,1:].min(0)))
    print("SYMMETRIC MOMENTA. V2 V1 = h*identity, LO, gA=1.27: h is not a sum of |A|^2 and changes sign although A does not vanish")
    for f,nm in ((True,"kernel"),(False,"full")):
        h=lambda E: root_coefficient(E,True,f)[0][0,0].real; z=brentq(h,1.5,1.55)
        print(nm,"h at E=1.3, 1.4, 1.5, 1.599:",[float(round(h(E),4)) for E in (1.3,1.4,1.5,1.599)],f"zero at E={z:.4f}, |A| there {root_coefficient(z,True,f)[1]**.5:.3f}")
