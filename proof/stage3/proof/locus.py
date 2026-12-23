"""Enclosures for the angular minimum and half-speed crossing at one spin."""
from observable import *
from contact import parameter
from flint import arb_poly as Poly

def line(M,n,Z,b):
    t=parameter(b)
    assert abs(t)<1 and 0 in bfun(t)-b
    w=np.array([t.chebyshev_t(i) for i in range(n)],object)
    return np.sum(Z[:,:,:2]*w[:,None,None],axis=0)

class Rotation:
    def __init__(self,z,c,b):
        self.c=c
        l,h=rd(c.l),rd(c.r)
        s=Poly([(l+h)/2,(h-l)/2]);p=s*s
        z=basis(c,z[None,:,:])
        f,g,m,n=[Poly(v.tolist())*Poly([b])+Poly([1]) for v in mul(powers(c.n+1),z[:,:,0].T).T]
        So=f*(2-p*f); Si=m*(2-p*m)
        u=Si*g
        v=So*n*(1-Si*p*Poly([b/(1+b)]))
        self.P=u-v;self.Q=2*(u+v)
        self.A=self.P.derivative()*self.Q-self.P*self.Q.derivative()
        self.B=self.A.derivative()*self.Q-2*self.A*self.Q.derivative()
        self.p=p;self.h=h;self.l=l
        self.y=s;self.i=m;self.o=f
    def values(self,Y):
        d=self.Q(Y);n=self.P(Y)
        assert d>0
        return self.p(Y),n/d,self.A(Y)/d**2,self.B(Y)/d**3
    def valp(self,p):
        return self.values((p.sqrt()*2-self.l-self.h)/(self.h-self.l))
def root(P,l,h,k):
    assert P.valp(l)[k]<0 and P.valp(h)[k]>0
    for i in range(95):
        t=(l+h)/2
        if P.valp(t)[k].mid()<0:l=t
        else:h=t
    return (l+h)/2
def test(R):
    for i,q in enumerate(R):
        if i<6:continue
        print(i,'at',float(q.l)**2,'L,d',*[x.str(7) for x in q.values(a(-1))[1:3]])
def solve(R,b,mi,zi,hp,hs,M):
    def loc(v):
        return next(i for i,x in enumerate(R) if x.l*x.l<v<x.h*x.h)
    s,t=loc(mi),loc(zi)
    m,z=R[s],R[t]
    pm=root(m,m.l**2,m.h**2,2);pz=root(z,z.l**2,z.h**2,1)
    u=m.valp(pm)[1]
    print('b',b.str(10),'spin',(2*b.sqrt()/(1+b)).str(18),'brackets',s,t,flush=True)
    print('minimum trial',pm.str(18),u.str(18),'zero trial',pz.str(18),flush=True)
    # For real positive end slopes, with Q=q_o+q_i>0.98,
    # |delta(Omega/Omega_H)| <= M*y^.25/.98
    e=M/rd('.98')
    d=rd(hp);w=rd(hs)
    assert pm+d<pz-w and m.l**2<pm-d<pm+d<m.h**2 and z.l**2<pz-w<pz+w<z.h**2
    print('margins',*(v.str(6) for v in [m.valp(pm+d)[1]-u,m.valp(pm-d)[1]-u,z.valp(pz+w)[1],-z.valp(pz-w)[1]]),'unit error',e.str(6))
    em=e*m.h.sqrt().sqrt()
    assert m.valp(pm+d)[1]-u>2*em and m.valp(pm-d)[1]-u>2*em
    assert z.valp(pz+w)[1]>e and z.valp(pz-w)[1]<-e
    # Establish the minimum of the reference in the selected panel by convexity.
    # Other panels and the two half-speed signs are tested by range exclusion.
    init=11
    assert 0<init<=s<=t
    i0=rd(R[init].l)**2
    assert -u>100*e
    # Account for trial value at a nearby minimizer via convex tangent inequality.
    um=m.valp(pm)[2].abs_upper()*2
    print('trial stationary tolerance',um.str(6))
    assert um<rd('1e-21')
    def step(i,lo,hi,lev=0):
        assert lev<55,(i,lo.str(10),hi.str(10))
        P=R[i];c=(lo+hi)/2
        Y=a(c,(hi-lo)/2)
        try:
            p,v,a1,a2=P.values(Y)
            if i==s:assert a2>0
            else:assert v>u+2*e
            if i>=init:
                e0=e*P.h.sqrt().sqrt()
                if i==t:
                    assert a1>0
                elif i<t:assert v<-e0
                else:assert v>e0
            return 1
        except AssertionError:
            return step(i,lo,c,lev+1)+step(i,c,hi,lev+1)
    print('number of boxes',sum(step(i,a(-1),a(1)) for i in range(len(R))))
    print('minimizer',pm.str(17),'+/-',d.str(4))
    print('value range, relative to 1/2',(u-um-em).str(18),(u+em).str(18))
    print('lower cap',i0.str(12),'crossing',pz.str(17),'+/-',w.str(4))
    print('horizon, infinity angles in degrees at minimum and crossing')
    for P,v,width in [(m,pm,d),(z,pz,w)]:
        pp=a(v,width)
        Y=(pp.sqrt()*2-P.l-P.h)/(P.h-P.l)
        print(*[((1-pp*f(Y)+a(0,rd('1e-14'))).acos()*180/a.pi()).str(15) for f in [P.i,P.o]])
    print('all checks passed')
if __name__=='__main__':
    ctx.prec=352
    M,n=start();Z=traces(M)
    b=rd(2)/5
    V=line(M,n,Z,b)
    R=[Rotation(V,c,b) for c in M.panels]
    test(R)
    solve(R,b,rd('.0034'),rd('.0077'),'1e-7','1.5e-12',rd('2e-15'))

