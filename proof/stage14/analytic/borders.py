"""Elementary partial-derivative majorants. Coefficients of D, q, and an end slope."""
from itertools import product
from math import factorial
from fractions import Fraction as F
J=[t for t in product(range(4),repeat=3) if sum(t)<=3]
Z=(0,0,0)
D=(1,0,0);W=(0,1,0);E=(0,0,1)
class P:
    def __init__(self,x=0):
        self.v={Z:F(str(x))} if isinstance(x,(float,int,F)) else x
    def __getitem__(self,i):return self.v.get(i,F(0))
    def __add__(self,o):
        if not isinstance(o,P):o=P(o)
        return P({j:self[j]+o[j] for j in J})
    __radd__=__add__
    def __mul__(self,o):
        if not isinstance(o,P):o=P(o)
        v={}
        for i,x in self.v.items():
            for j,y in o.v.items():
                k=tuple(a+b for a,b in zip(i,j))
                if sum(k)<=3:v[k]=v.get(k,F(0))+x*y
        return P(v)
    __rmul__=__mul__
    def __pow__(self,n):
        if n==0:return P(1)
        return self*self**(n-1)
    def delta(self):
        h=P(self.v.copy())
        h.v[Z]=F(0)
        return h
    def inv(self,upper):
        x=F(str(upper))
        v=self.delta()*x
        return x*(1+v+v*v+v*v*v)
    def deriv(self,j):
        return self[j]*factorial(j[0])*factorial(j[1])*factorial(j[2])
def val(x,j):
    return float(x.deriv(j))
def info(p):
    for i in range(4):
        print(' | '.join('%s %.3g'%(''.join(map(str,k)),val(p,k)) for k in J if sum(k)==i and p[k]),end='    ')
    print()
def vmax(p):return tuple(max(val(p,k) for k in J if sum(k)==j) for j in range(4))


from math import isqrt
size=40
def rows(k):
    lo=F(k,size); w=F(k+1,size)
    # |s|^2=(1-|1-t|^2)^2 + 4(Im t)^2
    u=(1-lo**2)**2+F('.0501')**2
    s0=F(isqrt(u.numerator*10**12//u.denominator)+1,10**6)
    beta=F('.491')
    ih0=min(F('1.962'),1/(1-beta*s0))
    eta=F('.972')
    q=P({Z:F('1.241'),W:F(1)})
    lam=P({ (0,0,i): F('.507')*F('1.012')**i for i in range(4)})
    o=P({(0,0,i):F('.278')*F('1.012')**i for i in range(4)})
    mu=P(.291)+o.delta()
    it=q.inv(2.04)
    # Bounds for t_D, t_DD, t_DDD
    t1=s0*ih0
    t2=2*w*s0*ih0**3
    t3=2*s0*(s0+2*w*w)*ih0**4+12*beta*w*w*s0*s0*ih0**5
    t=P({D:t1,(2,0,0):t2/2,(3,0,0):t3/6})
    s=P(s0)+2*w*t+t*t
    ih=(s*beta).inv(ih0)
    S=P(min(F('2.05'),F('1.031')*(1+w)))
    iS=P(min(F('2.98'),1/max(F('.25'),1-w*w)))
    for i in range(3):
        L=2*(P(w)+t)*ih
        S.v[(i+1,0,0)]=(L*S)[i,0,0]/(i+1)
        iS.v[(i+1,0,0)]=(L*iS)[i,0,0]/(i+1)
    G=S*ih**2
    G.v[Z]=min(G[Z],F('3.95'))
    c=1+eta*(s*o).delta()
    H=c**2*ih**2*it
    N=16*mu**2*G*it
    R=F('.5')*it*iS*c**2
    neutral=2*q+it*F('.5')
    neutral.v[Z]=F('.90')
    neutral.v[W]=F('1.69')
    A=2*(beta+t.inv(1.034))*ih
    red=q*A+eta*o*it+eta**2*S*F('.5')*o**2*it
    redall=red+neutral*iS
    call=P({Z:F('1.415'),E:F('1.141')})
    js=8*lam**2*(q+call)*it**2
    jr=32*lam**2*(P({Z:F('1.241'),E:F('1')}))**2*it**2
    load=8*(mu**2*it**2+lam**2)
    e=2*eta*S*o+eta**2*S*s*o**2
    h1=e*ih**2*it
    r1=F('.5')*it*iS*e
    def spec(v,d=3,ends=False):
        return tuple(max([v.deriv(j) for j in J if sum(j)==i and (not ends or j[2])]+[0]) for i in range(d+1))
    return {
       'static':spec(R),'H':spec(H),'N':spec(N),'red':spec(red),'all':spec(redall),
       'js':spec(js,2),'jr':spec(jr,2),'load':spec(load,2),'Hend':spec(h1,3,True),'Send':spec(r1,3,True),
       'redmix': (red.deriv((1,1,0)),red.deriv((1,0,1))), 'iS':spec(iS),
       't':(t1,t2,t3),'Hq':(H.deriv(W),H.deriv(E)),'Nq':(N.deriv(W),N.deriv(E))}
def jets():
    if not __debug__:raise RuntimeError("run with assertions enabled")
    R=[rows(k) for k in range(size)]
    bounds={
      'static':(4,8,27,172), 'H':(8,17,177,2201), 'N':(11,42,399,5190),
      'red':(9,15,126,1485),'all':(9,16,134,1540),
      'js':(23,102,638), 'jr':(53,216,1317), 'load':(5,12,71),
      'Hend':(1,17,177,2201),'Send':(1,8,27,172),'redmix':(13,.65),
      'iS':(3,6.18,18,84),'t':(1.97,3.6,33.1),'Hq':(23,22),'Nq':(23,22)}
    assert R[0].keys()==bounds.keys()
    for name in R[0]:
        V=[max(row) for row in zip(*(r[name] for r in R))]
        assert all(x<F(str(y)) for x,y in zip(V,bounds[name],strict=True))
        print(name,*["%.7f"%float(v) for v in V])
if __name__=='__main__':jets()

