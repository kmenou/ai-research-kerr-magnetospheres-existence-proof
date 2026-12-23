"""All-spin wall checks and an exact rational-function solution jet at d=1.

Use Q[sqrt(33)][v,v**-1] with v=z-z_minus. No radial or label sampling
in the stream residual. Parameter n is the highest even load order / 2.
"""
from flint import fmpq as Q, fmpq_poly as Poly
import sympy as sp
import sys

def general():
    d,z=sp.symbols('d z')
    b=d**2
    a=2*d/(1+b)
    h=(1+b)/2
    rho=1+b*z*z
    L=z*z*(1-z)*(1-b*z)
    g=1-b*(1+2*b)*z*z+2*b*(1+b)*z**3
    B=h*z*z-rho/4
    c=1-a*d/4
    k=h*h*L*c**2-d*d*B**2
    def check(v):
        assert sp.cancel(v)==0
    check(k-(-b/16+h*h*z*z*(1-a*a*b/16)-2*h**3*z**3*c**2))
    check(g-4*B-2*(1-z)*(1-b*z)*(1+(1+b)*z))
    check(g+4*B-2*(1+b)*z*z*(1-b+b*z))
    check(d*d*(g**2/16-B**2)/(h*h*L)-b/(1+b)*(1-b+b*z)*(1+(1+b)*z))
    check(g-(1-b+b*(1-3*z*z+4*z**3))-2*b*(1-b)*z*z*(1-z))
    # Projective direction at the outer endpoint in the two charts.
    y=sp.symbols('y')
    check(sp.cancel(k.subs(z,d*y)/d**2).subs(d,0)-(y*y/4-sp.Rational(1,16)))
    check(sp.cancel(k.subs(d,z*y)/z**2).subs(z,0)-(sp.Rational(1,4)-y*y/16))
    print('All-spin wall polynomial, pressure, convex bound and both charts passed.')

def determinant():
    z,b=sp.symbols("z b")
    h=(1+b)/2
    v=b/(2*(1+b))
    c=1-v
    B=h*z*z-(1+b*z*z)/4
    k=sp.cancel(-b/16+h*h*z*z*(1-v*v)-2*h**3*z**3*c**2)
    g=1-b*(1+2*b)*z*z+2*b*(1+b)*z**3
    L=z*z*(1-z)*(1-b*z)
    assert sp.cancel(k.subs(z,-sp.Rational(1,4))-(b**3+17*b**2-24*b+20)/1024)==0
    def row(p):
        n,den=sp.cancel(p).as_numer_denom()
        q=sp.rem(n,k,z).expand()
        return [sp.factor(q.coeff(z,j)/den) for j in range(3)]
    V=sp.Matrix([row(B),row(g*g),row(L*sp.diff(k,z)*g*sp.diff(g,z)-2*b*(1+v)/c*(B*g)**2)])
    coeff=[-512,-6016,-31296,-94304,-178032,-207832,-128580,-8462,33535,742,
           -14485,2974,8037,296,-1224,48]
    assert all(c<0 for c in coeff[:7]) and sum(max(c,0) for c in coeff)<-coeff[6]
    T=sum(c*b**i for i,c in enumerate(coeff))
    assert sp.cancel(V.det()-b**2*(b-2)*T/(32*(b+1)**3*(b+2)**9))==0
    print('negative-root determinant passed')

def cv(a):
    return a if isinstance(a,Laurent) else Laurent(a)
class Laurent:
    __slots__=('a','b','h')
    def __init__(self,a=0,b=0,h=0):
        self.a=Poly(a)
        self.b=Poly(b)
        self.h=h
        if self.a.is_zero() and self.b.is_zero(): self.h=0
        else:
            while not self.a[0] and not self.b[0]:
                self.a=self.a.right_shift(1)
                self.b=self.b.right_shift(1)
                self.h+=1
    def zero(self):
        return self.a.is_zero() and self.b.is_zero()
    def __neg__(self):
        return Laurent(-self.a,-self.b,self.h)
    def __add__(self,v):
        if isinstance(v,Jet):return NotImplemented
        v=cv(v)
        h=min(self.h,v.h)
        return Laurent(self.a.left_shift(self.h-h)+v.a.left_shift(v.h-h),
                       self.b.left_shift(self.h-h)+v.b.left_shift(v.h-h),h)
    __radd__=__add__
    def __sub__(self,v):return self+(-v)
    def __rsub__(self,v):return (-self)+v
    def __mul__(self,v):
        if isinstance(v,Jet):return NotImplemented
        v=cv(v)
        return Laurent(self.a*v.a+33*self.b*v.b,self.a*v.b+self.b*v.a,self.h+v.h)
    __rmul__=__mul__
    def __pow__(self,p):
        if p<0:return (1/self)**(-p)
        v=Laurent(1)
        for i in range(p):v=v*self
        return v
    def __truediv__(self,v):
        v=cv(v)
        n=self*Laurent(v.a,-v.b)
        norm=v.a*v.a-33*v.b*v.b
        a,sa=divmod(n.a,norm)
        b,sb=divmod(n.b,norm)
        assert sa.is_zero() and sb.is_zero(), 'nonremovable denominator'
        return Laurent(a,b,n.h-v.h)
    def __rtruediv__(self,v):return cv(v)/self
    def deriv(self):
        def d(p):return p.derivative().left_shift(1)+p*self.h
        return Laurent(d(self.a),d(self.b),self.h-1)
    def at(self,r):
        y=r-minus
        if self.zero():return Laurent()
        q=Laurent()
        for j in range(max(self.a.degree(),self.b.degree()),-1,-1):
            q=q*y+Laurent(self.a[j],self.b[j])
        return q*y**self.h
    def number(self):
        assert self.h==0 and self.a.is_constant() and self.b.is_constant()
        return sp.Rational(str(self.a[0]))+sp.sqrt(33)*sp.Rational(str(self.b[0]))
    def show(self):
        return str(self.number().evalf(17))

def jet(t):
    return t if isinstance(t,Jet) else Jet([t])
class Jet:
    def __init__(self,values):
        self.x=[cv(v) for v in values[:N+1]]+[Laurent()]*(N+1-len(values))
    def __getitem__(self,i):return self.x[i]
    def __add__(self,v):
        v=jet(v)
        return Jet([self[i]+v[i] for i in range(N+1)])
    __radd__=__add__
    def __neg__(self):return Jet([-v for v in self.x])
    def __sub__(self,v):return self+(-v)
    def __rsub__(self,v):return -self+v
    def __mul__(self,v):
        v=jet(v)
        vals=[Laurent() for i in range(N+1)]
        for i,a in enumerate(self.x):
            if a.zero():continue
            for j,b0 in enumerate(v.x[:N+1-i]):
                if not b0.zero(): vals[i+j]=vals[i+j]+a*b0
        return Jet(vals)
    __rmul__=__mul__
    def __pow__(self,n):
        v=jet(1)
        for i in range(n):v=v*self
        return v
    def dp(self):return Jet([self[i]*i for i in range(1,N+1)])
    def dz(self):return Jet([v.deriv() for v in self.x])

minus=Laurent(3,-1)/12
outer=Laurent(1)/3
inner=Laurent(3,1)/12
z=minus+Laurent(1,0,1)
L=z*z*(1-z)**2
rho=1+z*z
g0=1-3*z*z+4*z**3
B0=z*z-rho/4
k0=9*L/16-B0**2
AssertCubic=k0+9*(z-outer)*(z-inner)*(z-minus)/8
assert AssertCubic.zero()

def residual(f,o,U):
    # Direct chain rule for sigma^2 w^3 times the stream operator.
    w=f.dp()
    j=f.dz()
    s=f*(2-f)
    st=2*(1-f)
    sig=1+z*z*(1-s)
    c=1-s*o
    B=z*z-rho*o
    n=L*c*c-s*B*B
    nt=-st*(2*L*c*o+B*B)
    nz=L.deriv()*c*c-4*z*s*B*(1-o)
    no=2*s*(rho*B-L*c)
    A=-j.dz()*w*w+2*j*w*w.dz()-j*j*w.dp()
    R=n*sig*(L*A-s*w.dp())
    R+=w*w*(s*(nt*sig+n*z*z*st)-L*j*(nz*sig-n*2*z*(1-s)))
    R+=Q(1,2)*no*o.dp()*sig*(s+L*j*j)*w+sig**3*w**3*U.dp()
    return R

def build(g,n,verbose=False):
    global N
    N=2*n+1
    f=Jet([1,g]);o=Jet([Q(1,4)]);U=Jet([Q(1,32)]);H=Jet([Q(-1,4)])
    for m in range(1,n+1):
        i=2*m
        V=residual(f,o,U)[i-1]
        def row(r):
            G=g.at(r)
            return B0.at(r)*4/(3*G*G),-V.at(r)/(i*G**3)
        ao,bo=row(outer)
        ai,bi=row(inner)
        du=(bi-bo)/(ai-ao)
        dv=bo-ao*du
        o.x[i]=du;U.x[i]=dv
        H.x[i]=(dv-(H*H)[i]/2)*(-4)
        co=V+i*((rho*B0-3*L/4)*g*du+g**3*dv)
        f.x[i+1]=co/(k0*i*(i+1))
        if verbose:
            print('order',i,'Omega, H coefficients',du.show(),H[i].show(),
                  'pole order in f',max(0,-f[i+1].h),flush=True)
            if i==2:print('exact curvatures',2*du.number(),2*H[i].number())
    assert all(v.zero() for v in (H*H-2*U).x)
    R=residual(f,o,U)
    assert all(R[i].zero() for i in range(2*n))
    return f,o,U,H

def test(n):
    f,o,U,H=build(g0,n,True)
    C=(f[3]*(z-minus)).at(minus)
    gamma=(L*g0*g0).at(minus)
    print('residue and gamma',C.number(),gamma.number())
    for m in range(1,n+1):
        Fm=f[2*m+1]
        assert Fm.h==1-2*m and max(Fm.a.degree(),Fm.b.degree())<=10*m+2
        assert ((Fm*(z-minus)**(2*m-1)).at(minus)-C).zero()
        C=-C*gamma*(2*m-1)**2/((2*m+2)*(2*m+3))
    for m in range(1,min(n,3)+1):
        poly=L*k0**(2*m-1)*(1+2*z)
        F,O,V,_=build(g0+poly,m)
        for i in range(2*m):
            assert (O[i]-o[i]).zero() and (V[i]-U[i]).zero()
        for r in [outer,inner]:
            li=L.at(r);G=g0.at(r)
            slope=k0.deriv().at(r)
            c=li*slope**(2*m-1)*(1+2*r)
            for j in range(m):
                p=2*(m-j)-1
                diff=F[2*j+1]-f[2*j+1]
                for k in range(p):
                    assert diff.at(r).zero()
                    diff=diff.deriv()/(k+1)
                assert (diff.at(r)-c).zero() and not c.zero()
                if j<m-1:
                    c=-li*G**2*p**2*c/((2*j+2)*(2*j+3))
            A=4*B0.at(r)/(3*G**2)
            lhs=A*(O[2*m]-o[2*m])+V[2*m]-U[2*m]
            assert (lhs-li*slope*c/(2*m*G)).zero()
        print('triangular variation order',2*m,'passed')
    print('Exact stream residual zero through order',2*n-1,'for all radii.')
if __name__=='__main__':
    general()
    determinant()
    test(int(sys.argv[1]) if len(sys.argv)>1 else 5)
