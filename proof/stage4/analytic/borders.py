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

def jets():
    q=P({Z:F('1.111'),W:F(1)})
    lam=P(1)
    lam.v={ (0,0,i): F('.507')*F('1.012')**i for i in range(4)}
    o=P(1)
    o.v={ (0,0,i): F('.270')*F('1.012')**i for i in range(4)}
    mu=P(.291)+o.delta()
    it=q.inv(2.04)
    # t_D=s/h, t_DD=2(1-t)s/h^3
    t=P({D:F('1.69'),(2,0,0):F('4.1')/2,(3,0,0):F('32')/6})
    s=P(1.003)+2*F('1.003')*t+t*t
    ih=(s*F('.396')).inv(1.68)
    # S=s/p, S_D=2(1-t)S/h. use recurrence.
    S=P(2.05);iS=P(1.26)
    for k in range(3):
        L=2*(F('1.003')+t)*ih
        S.v[(k+1,0,0)]=(L*S)[k,0,0]/(k+1)
        iS.v[(k+1,0,0)]=(L*iS)[k,0,0]/(k+1)
    G=S*ih**2
    G.v[Z]=F('2.89')
    c=1+F('.77')*s*o
    print('ih',vmax(ih),'s',vmax(s),'S',vmax(S),'iS',vmax(iS),'G',vmax(G))
    H=c**2*ih**2*it
    N=16*mu**2*G*it
    R=F('.5')*it*iS*c**2
    # reduced static. 2q-2+1/(2q)
    neutral=2*q+it*F('.5')
    neutral.v[Z]=F('.69')
    neutral.v[W]=F('1.64')
    A=2*(F('.396')+t.inv(1.034))*ih
    red=q*A+F('.77')*o*it+F('.77')**2*S*F('.5')*o**2*it
    redall=red+neutral*iS
    call=P({Z:F('1.23'),E:F('1.141')})
    js=8*lam**2*(q+call)*it**2
    jr=32*lam**2*(P({Z:F('1.075'),E:F('1')}))**2*it**2
    load=8*(mu**2*it**2+lam**2)
    for name,V in [('static',R),('H',H),('N',N),('red',red),('all',redall),('js',js),('jr',jr),('load',load)]:
        print(name,vmax(V))
    # End-slope partials after extracting one factor p.
    t=F('.77')
    e=2*t*S*o+t**2*S*s*o**2
    for U,B in [(R,(2,9,72,880)),(H,(9,48,550,9200)),(N,(9,127,1670,30400)),
                (red,(6,20,177,2530)),(redall,(7,23,198,2770)),
                (js,(21,91,571)),(jr,(40,162,988)),(load,(5,12,71))]:
        assert all(U.deriv(i)<B[sum(i)] for i in J if sum(i)<len(B))
    for U,B in [(e*ih**2*it,(0,48,550,9200)),(F('.5')*it*iS*e,(0,9,72,880))]:
        peak=[max(U.deriv(i) for i in J if i[2] and sum(i)==j) for j in range(1,4)]
        print('slope derivatives after extracting p',*[float(j) for j in peak])
        assert all(j<l for j,l in zip(peak,B[1:]))
    assert red.deriv((1,1,0))<18 and red.deriv((1,0,1))<F('.62')
    for U in (N,H):
        assert U.deriv(W)<18 and U.deriv(E)<16
    assert iS.deriv(D)<F("4.25") and iS.deriv((2,0,0))<32 and iS.deriv((3,0,0))<350
    print('Exact rational checks passed')
    return H,N,R,red,redall,js,jr,load
if __name__=='__main__':jets()
