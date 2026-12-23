"""A common complex radius for the cubic extracting band, including slow spin.
Only real Arb intervals and exact rationals are used. Python assertions required."""
from flint import arb,ctx
from fractions import Fraction as R
import math
ctx.prec=128
def a(x):
    if isinstance(x,arb):return x
    if isinstance(x,R):return arb(x.numerator)/x.denominator
    return arb(x)
def box(x,y):
    lo,hi=a(x).lower(),a(y).upper()
    return (hi+lo)/2+arb(0,((hi-lo)/2).upper())
def up(x):return abs(a(x)).upper()
def low(x):return x.lower()
def great(*u):return max(t.upper() for t in u)
one=a(1)
class C:
    # a real interval plus a complex disk about zero
    def __init__(self,v,r=0):self.v=a(v);self.r=a(r).upper()
    def hi(self):return (up(self.v)+self.r).upper()
    def lo(self):return (abs(self.v).lower()-self.r).lower()
    def left(self):return (low(self.v)-self.r).lower()
    def __sub__(self,b):return self+-b
    def __rsub__(self,b):return b+-self
    def __neg__(self):return C(-self.v,self.r)
    def __add__(self,b):
        if isinstance(b,C):return C(self.v+b.v,self.r+b.r)
        return C(self.v+b,self.r)
    __radd__=__add__
    def __mul__(self,b):
        if isinstance(b,C):
            return C(self.v*b.v,self.r*b.hi()+up(self.v)*b.r)
        return C(self.v*b,self.r*up(b))
    __rmul__=__mul__
    def inv(self):
        m=self.lo()
        assert m>0,('nonzero',self.v,self.r)
        return C(1/self.v,self.r/(abs(self.v).lower()*m))
    def __truediv__(self,b):
        return self*b.inv() if isinstance(b,C) else self*(one/b)
    def __rtruediv__(self,b):return self.inv()*b
    def __pow__(self,j):
        if j==2:return self*self
        if j==3:return self*self*self
        raise ValueError(j)
def roots(d):
    b=d**2;u=(2+b)*(2+3*b);v=(1+b)*(2+b)**2
    def test(small,sgn,l,r,direction):
        def f(n):
            z=one*sgn*n/1024
            return (z*z*(u-v*(d*z if small else z))-(1 if small else b))*direction
        assert f(l)<0 and f(r)>0,(small,sgn,d,f(l),f(r))
        j0,j1=l,r
        while j1-j0>1:
            k=(j1+j0)//2
            if f(k)<0:j0=k
            else:j1=k
        j2,j3=l,r
        while j3-j2>1:
            k=(j3+j2)//2
            if f(k)>0:j3=k
            else:j2=k
        assert f(j0)<0 and f(j3)>0 and j0<j3
        return box(R(j0,1024),R(j3,1024))
    return test(True,-1,128,768,1),test(True,1,160,600,1),test(False,1,640,1088,-1)

def power(d,x,t,r,root=False):
    b=d**2;h=(1+b)/2
    z=C(x,(x+d)*r);Z=C(t,(1-t)*r/(1-r));delta=(1-t).upper()/(1-r)
    # Z=z/(z+d), |d/(z+d)|<=delta
    L=z**2*(1-z)*(1-z*b)
    LS=Z**2*(1-z)*(1-z*b)
    B0=(z**2*(2+b)-1)/4
    rho=1+z**2*b
    om=C(one/4,wo)
    c=1-om*(b/h)*C(1,sf**2)
    B=B0-rho*C(0,wo)
    s=C(1,sf**2);sig=1+z**2*b*C(0,sf**2)
    D=s+LS*C(0,sj**2)
    # Taylor expansion of the wall slope polynomial and its derivative
    g0=1+x**2*b*(-(1+2*b)+2*(1+b)*x)
    g1=2*b*x*(-(1+2*b)+3*(1+b)*x)
    g2=b*(-(1+2*b)+6*(1+b)*x)
    g3=2*b*(1+b)
    dx=(x+d).upper()*r
    w=C(g0,sw+dx*(up(g1)+dx*(up(g2)+dx*g3.upper())))
    gdot=(x+d).upper()*(1+r)*(up(g1)+dx*(2*up(g2)+3*dx*g3.upper()))
    assert D.lo()>0 and sig.lo()>0 and c.lo()>0 and w.lo()>0
    # n=sigma*k.  Tb bounds |n_s/b|, Oo bounds |n_omega/(2b)|.
    Tb=(L*c*om*(2*h)+B**2).hi()
    Oo=(s*(rho*B-L*c*h)).hi()
    Nz=(Z*((1-z)*(1-z*b)*2-z*(1+b-2*z*b))*(h**2)*c**2
                    -Z*s*B*(4*b)*(h-om*b)).hi()
    if root:
        # At a moving root k=0.
        Am=s*B*D/(c*sig*w**2)
        Em=(s.hi()*2*sf*Tb+((s*B**2)/(c**2*h**2)).hi()*Nz*sj)/(sig.lo()**2*w.lo())
        return Am,Em
    # N in the inverse equation, divided by (z+d)^2 and multiplied by sigma.
    K=(L*(h**2)*c**2-s*B**2*b).hi()/sig.lo()  # unscaled |k|
    a1=s.hi()*2*sf*delta**2*(Tb+(z**2).hi()*K)
    a2=LS.hi()*sj*(Nz+2*b.upper()*Z.hi()*sf**2*K)
    n1=w.hi()**2*(a1+a2)
    n2=delta**2*(Oo*D.hi()*w.hi()*omega_p+sig.hi()**2*w.hi()**3*U_p)
    delta_K=delta**2*(2*Oo*wo+Tb*sf**2)
    mneg=(t+(1-t)*neg).lower()-r
    mout=max(abs(t-(1-t)*outer).lower()-r,r0*(1-t).lower()*(1+outer.lower()))
    minn=max(abs(x-inner).lower()-r*(x+d).upper(),r0*(inner+d).lower())
    assert min(mneg,mout,minn)>0,(x,t,d,mneg,mout,minn)
    K0=(1+b).lower()*(2+b).lower()**2/16*mneg*mout*minn/(1+r)**2
    assert K0>delta_K,(float(K0),float(delta_K),d,x,t)
    ratio=(n1+n2)/(K0-delta_K)
    # Rescaled inhomogeneous part and operator multiplying the radial derivative.
    load=great(omega_p/wo,U_p/wu)
    fmass=great(w.hi()/sf,gdot/sj,(LS.hi()*sj*(w.hi()**2+2*w.hi()*gdot)+ratio)/(sw*D.lo()),load)
    amass=great(sw/sj,LS.hi()*(w.hi()**2*sj/sw+2*sj*w.hi())/D.lo())
    return fmass,amass,ratio,delta_K/K0


def test(params,nd=128,nx=64):
    global r0,r1,sf,sj,sw,wo,wu,omega_p,U_p,neg,outer,inner
    r0,r1,sf,sj,sw,wo,wu=[a(R(str(s))) for s in params]
    print("bounds",params,nd,nx,flush=True)
    count=0;mx=[a(0)]*6
    for i in range(nd):
        l,h=R(i,nd),R(i+1,nd)
        d=box(l,h)
        neg,outer,inner=roots(d)
        assert inner-d*outer>r1*(inner+d*outer+2*d)
        oa,oe=power(d,d*outer,outer/(1+outer),r0,True)
        ia,ie=power(d,inner,inner/(inner+d),r0,True)
        gap=ia.left()+(-oa).left()
        assert gap>0,(d,gap)
        omega_p=((oe+ie)/gap).upper()
        U_p=((oa.hi()*ie+ia.hi()*oe)/gap).upper()
        for j in range(nx):
            x0,x1=R(j,nx),R(j+1,nx)
            x=box(x0,x1)
            t0=x0/(x0+h);t1=x1/(x1+l)
            n=max(1,math.ceil(16*(t1-t0)))
            for k in range(n):
                t=box(t0+(t1-t0)*k/n,t0+(t1-t0)*(k+1)/n)
                Fm,Am,ratio,move=power(d,x,t,r1)
                count+=1
                mx=[great(v,m) for v,m in zip([Fm,Am,ratio,move,omega_p,U_p],mx)]
    print(count,[float(u) for u in mx])
    assert count==8820
    assert all(t<a(R(s)) for t,s in zip(mx,['280','1.25','10','.066','.028','.012']))
    B=280; W=a(R('1.25'))*3*(1+r1)/(r1-r0)
    assert W<a(216)
    h=a(1)/5
    assert (h-3*h**2/2)/(B+W*h)>a(1)/2500
    print("All root, evolution and derivative inequalities passed on the full spin range.")
    print("Cauchy majorant radius > 1/2500, scaled increment < 1/5.")
if __name__=='__main__':
    if not __debug__:raise RuntimeError("keep assertions enabled")
    test(['.014','.032','.009','.065','.07','.0003','.001'],256,32)
