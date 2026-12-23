#!/usr/bin/env python3
"""Independent tensor calculation on an extracting Kerr band.

Usage: python maxwell.py /path/to/band-a080.json or use band-a100.json
Only python-flint is required. This script decodes the exact example without
using the stream recurrence or its residual. It computes J by differentiating
the raised two-form in (T,r,t,phi), where t=1-cos(theta). Error bounds include
Cauchy tails from Note 01, Appendix A. Arithmetic tests are consistency checks
at points. The identities on the full band use the analytic proof.
"""
from pathlib import Path
from math import factorial,comb,prod
from itertools import combinations
from flint import arb as A, fmpq as Q, ctx
import json,sys
if not __debug__:raise RuntimeError("keep assertions enabled")
ctx.prec=320
base=Path(__file__).resolve().parent
src=Path(sys.argv[1]) if len(sys.argv)>1 else base/'band-a080.json'
if len(sys.argv)==1 and not src.exists():src=base.parent/'examples/band-a080.json'
data=json.loads(src.read_text())
# Use the strictly increasing signed polynomial on the negative axis.
if data['b']=='1/4':
    assert data['minimal_polynomial']==['16','0','-396','405']
    def poly(x):return 16-396*x*x+405*x**3
    d=Q(1,2)
elif data['b']=='1':
    assert data['minimal_polynomial']==['-1','-3','6']
    def poly(x):return 1+3*x-6*x*x
    d=Q(1)
else:
    raise ValueError("expected the a=4/5 or a=1 exact example")
print("spin",2*d/(1+d*d))
left,right=Q(-1),Q(0)
for _ in range(300):
    mid=(left+right)/2
    if poly(mid)<0:left=mid
    else:right=mid
assert poly(left)<0<poly(right)
root=A((left+right)/2,(right-left)/2)
def number(row):return sum((A(Q(x))*root**i for i,x in enumerate(row)),A(0))
f=[{int(k):number(v) for k,v in row.items()} for row in data['f_in_p_minus_1']]
o=[number(row)*d for row in data['omega_over_d']]
h=[number(row)*d for row in data['H_over_d']]
n=len(f)
assert n==len(o)==len(h) and n in (12,14) and o[-1].is_zero() and h[-1].is_zero()
assert all(not row for row in f[2::2])
R=Q(1,2500); P=Q(-1,100000); eta=abs(P)/R
def falling(k,n):return prod(k-i for i in range(n))
def tail(m,k):
    # Universal bound for k label derivatives with unit sup, all degrees >= m.
    return factorial(k)*sum(comb(m,i)*eta**(m-i)/(1-eta)**(1+k-i)
                   for i in range(k+1))/R**k
def ball(x,radius):return x+A(0,A(radius).upper())
def load(v,k):
    # |o-o0| <= d*0.00006. As Re sqrt(2U)>0, the denominator in
    # sqrt(2U)-1/4=2(U-1/32)/(sqrt(2U)+1/4) has modulus >= 1/4.
    # For |U-1/32|<=0.0002 this gives |H-H0|<=d*0.0016.
    return ball(sum(v[j]*falling(j,k)*P**(j-k) for j in range(k,len(v))),
                d*Q(16,10000)*tail(n,k))
def fd(z,l,k):
    # Mixed z and label derivatives. The analytic norm on the radial disk of
    # radius 0.014(z+d) gives |f-1| <= 0.0018 at every complex label |P| <= R.
    x=A(z)-root
    radius=Q(14,1000)*(z+d)
    value=sum(sum((c*falling(i,l)*x**(i-l) for i,c in f[j].items()),A(0))
              *falling(j,k)*P**(j-k) for j in range(k,len(f)))
    # The sharper derivative bound follows from |f_p-g| <= 0.014 on
    # the same polydisk. Degree n+1 in f becomes degree n in f_p.
    err=Q(14,1000)*tail(n,k-1) if k else Q(18,10000)*tail(n+1,0)
    return ball(value,err*factorial(l)/radius**l)

class D:
    """Value and two physical partial derivatives in r,t."""
    def __init__(self,v,r=0,t=0):self.v=A(v);self.r=A(r);self.t=A(t)
    def __neg__(self):return D(-self.v,-self.r,-self.t)
    def __add__(self,y):
        if not isinstance(y,D):y=D(y)
        return D(self.v+y.v,self.r+y.r,self.t+y.t)
    __radd__=__add__
    def __sub__(self,y):return self+-y
    def __rsub__(self,y):return -self+y
    def __mul__(self,y):
        if not isinstance(y,D):y=D(y)
        return D(self.v*y.v,self.r*y.v+self.v*y.r,self.t*y.v+self.v*y.t)
    __rmul__=__mul__
    def inv(self):
        u=1/self.v
        return D(u,-u*u*self.r,-u*u*self.t)
    def __truediv__(self,y):return self*(y if isinstance(y,D) else D(y)).inv()
    def __rtruediv__(self,y):return self.inv()*y
    def derivative(self,i):return (A(0),self.r,self.t,A(0))[i]

def point(z):
    a=D(2*d/(1+d*d));r=D(2/(1+d*d)/z,1);t=D(fd(z,0,0),0,1)
    zr=-A(z)/r.v; zrr=-2*zr/r.v
    fr=fd(z,1,0)*zr; frr=fd(z,2,0)*zr*zr+fd(z,1,0)*zrr
    fp=fd(z,0,1); frp=fd(z,1,1)*zr; fpp=fd(z,0,2)
    pr=-fr/fp; pt=1/fp
    prr=-(frr+2*frp*pr+fpp*pr*pr)/fp
    prt=-(frp+fpp*pr)*pt/fp; ptt=-fpp*pt*pt/fp
    def physical(v):
        dv=load(v,1)
        return D(load(v,0),dv*pr,dv*pt)
    O,H=physical(o),physical(h)
    s=t*(2-t);R0=r*r+a*a;Delta=R0-2*r;S=R0-a*a*s
    assert Delta.v>0 and O.v>0 and H.v<0
    K=range(4)
    def matrix():return [[D(0) for j in K] for i in K]
    g=matrix();u=matrix()
    g[0][0]=-1+2*r/S
    g[0][3]=g[3][0]=-2*a*r*s/S
    g[1][1]=S/Delta
    g[2][2]=S/s
    g[3][3]=s*(R0+2*a*a*r*s/S)
    u[0][0]=-(R0*R0-a*a*Delta*s)/(Delta*S)
    u[0][3]=u[3][0]=-2*a*r/(Delta*S)
    u[1][1]=Delta/S
    u[2][2]=s/S
    u[3][3]=(Delta-a*a*s)/(Delta*S*s)
    def small(v,tol='1e-12'):
        assert v.is_finite() and v.contains(0) and abs(v)<A(tol),v
    for i in K:
        for j in K:
            x=sum(g[i][k]*u[k][j] for k in K)-int(i==j)
            for y in (x.v,x.r,x.t):small(y)
    det=(g[0][0]*g[3][3]-g[0][3]*g[3][0])*g[1][1]*g[2][2]
    small((det+S*S).v)
    dp=[D(0),D(pr,prr,prt),D(pt,prt,ptt),D(0)]
    form=[-O,D(0),D(0),D(1)]
    F=[[dp[i]*form[j]-dp[j]*form[i] for j in K] for i in K]
    F[1][2]=S*H/(Delta*s);F[2][1]=-F[1][2]
    for i,j,k in combinations(K,3):
        small(F[i][j].derivative(k)+F[j][k].derivative(i)+F[k][i].derivative(j))
    small((F[0][1]*F[2][3]-F[0][2]*F[1][3]+F[0][3]*F[1][2]).v)
    raised=[[sum(u[i][l]*u[j][m]*F[l][m] for l in K for m in K)
             for j in K] for i in K]
    J=[sum((S*raised[i][j]).derivative(i) for i in K)/S.v for j in K]
    force=[sum(F[i][j].v*J[j] for j in K) for i in K]
    for x in force:small(x)
    small(S.v*J[1]+load(h,1)*pt)
    small(S.v*J[2]-load(h,1)*pr)
    magnetic=sum(F[i][j].v*raised[i][j].v for i in K for j in K)/2
    norm=sum(g[i][j].v*J[i]*J[j] for i in K for j in K)
    power=-2*A.pi()*S.v*sum(raised[1][j].v*F[0][j].v for j in K)/pt
    small(power+2*A.pi()*O.v*H.v)
    assert magnetic>0 and power>0
    print('z =',z, 'r =',r.v.str(12),' t =',t.v.str(20))
    print('  J^mu (T,r,t,phi)',*[v.str(14) for v in J])
    print('  g(J,J)',norm.str(14),'  F^2/2',magnetic.str(14),'  dP/dp',power.str(14))
    print('  max |F_mu,nu J^nu| <=',max(abs(v).upper() for v in force).str(6))
    return norm,magnetic,power,J
if __name__=='__main__':
    for z in [Q(1,100),Q(1,10),Q(1,4),Q(1,2),Q(3,4),Q(9,10),Q(99,100)]:
        norm,magnetic,power,J=point(z)
        assert norm>0
        if z==Q(1,2) and d==Q(1,2):
            assert abs(norm-A('1.524900833e-13'))<A('8e-23')
            assert abs(magnetic-A('0.010770729009404'))<A('3e-16')
        if z==Q(1,2) and d==Q(1):
            assert abs(norm-A('1.418652036081e-11'))<A('7e-24')
            assert abs(magnetic-A('0.11805555555790'))<A('7e-15')
    print('Direct tensor and analytic tail checks passed.')

