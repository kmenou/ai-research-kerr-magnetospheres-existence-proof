#!/usr/bin/env python3
"""Exact Kerr band jets for arbitrary rational b=d^2 in (0,1].

Field elements are in Q[t]/m(t), t the unique negative root of k0,
m its minimal polynomial. Radial functions are finite Laurent polynomials
in v=z-t over that field. Physical loads are obtained by multiplying their
printed normalized expressions by d=sqrt(b). No curve fitting or root
samples enter the equations. Use --enclose for values with analytic tails.
"""
import argparse,json,sys
from flint import fmpq as Q, fmpq_poly as P, arb,ctx

def inv(c):
    g,u,_=c.xgcd(modulus)
    assert g==P(1)
    return u%modulus
def loc(r):
    return r if isinstance(r,Laurent) else Laurent(r)
class Laurent:
    def __init__(self,u):
        if isinstance(u,dict):
            self.a={i:p for i,p in u.items() if p}
        else:
            p=P(u)%modulus
            self.a={0:p} if p else {}
    def __getitem__(self,i):
        return self.a.get(i,P())
    def __add__(self,v):
        if isinstance(v,Jet):return NotImplemented
        v=loc(v)
        a=self.a.copy()
        for i,x in v.a.items():a[i]=a.get(i,P())+x
        return Laurent(a)
    __radd__=__add__
    def __neg__(self):return Laurent({i:-p for i,p in self.a.items()})
    def __sub__(self,v):return self+-v
    def __rsub__(self,v):return -self+v
    def __mul__(self,v):
        if isinstance(v,Jet):return NotImplemented
        v=loc(v);a={}
        for i,x in self.a.items():
            for j,y in v.a.items():a[i+j]=a.get(i+j,P())+x*y
        return Laurent({i:x%modulus for i,x in a.items()})
    __rmul__=__mul__
    def __pow__(self,n):
        if n<0:
            assert len(self.a)==1
            i,p=next(iter(self.a.items()))
            return Laurent({-i:inv(p)})**(-n)
        q=loc(1)
        for _ in range(n):q=q*self
        return q
    def __truediv__(self,v):
        return self*loc(v)**-1
    def __rtruediv__(self,v):
        return loc(v)*self**-1
    def dz(self):
        return Laurent({i-1:c*i for i,c in self.a.items() if i})
    def zero(self):return not self.a
    def scalar(self):
        assert not self.a or set(self.a)=={0}
        return self[0]
    def value(self,z):
        x=loc(z)-minus
        return sum((loc(a)*x**i for i,a in self.a.items()),loc(0))
    def quad(self):
        # Quotient and remainder of v^(-h) self modulo the two-root factor.
        if self.zero():return self,self,0
        h=min(self.a)
        a={i-h:p for i,p in self.a.items()}; q={}
        for i in range(max(a),1,-1):
            if i not in a:continue
            d=a.pop(i);q[i-2]=d
            for j in (0,1):a[i-2+j]=a.get(i-2+j,P())-(d*quadratic[j])%modulus
        return Laurent(q),Laurent(a),h
    def reduce(self):
        _,r,h=self.quad()
        factor=V if h>=0 else -(V+quadratic[1])/quadratic[0]
        for _ in range(abs(h)):
            w=r*factor
            r=loc(w[0])+V*w[1]-w[2]*(quadratic[0]+V*quadratic[1])
        return r[0],r[1]
    def divide_k(self):
        q,r,h=self.quad()
        assert r.zero(),"positive-root cancellation failed"
        out=q*V**(h-1)/k3
        assert (out*k0-self).zero()
        return out

def jet(s):
    return s if isinstance(s,Jet) else Jet([s])
class Jet:
    def __init__(self,v):
        self.v=[loc(y) for y in v[:N+1]]+[loc(0)]*(N+1-len(v))
    def __getitem__(self,i):return self.v[i]
    def __add__(self,x):
        x=jet(x)
        return Jet([a+b for a,b in zip(self.v,x.v)])
    __radd__=__add__
    def __neg__(self):return Jet([-a for a in self.v])
    def __sub__(self,x):return self+-x
    def __rsub__(self,x):return -self+x
    def __mul__(self,x):
        x=jet(x);v=[loc(0)]*(N+1)
        for i,p in enumerate(self.v):
            if p.zero():continue
            for j,q in enumerate(x.v[:N+1-i]):
                if not q.zero():v[i+j]=v[i+j]+p*q
        return Jet(v)
    __rmul__=__mul__
    def __pow__(self,n):
        out=jet(1)
        for _ in range(n):out=out*self
        return out
    def dp(self):return Jet([self[i]*i for i in range(1,N+1)])
    def dz(self):return Jet([p.dz() for p in self.v])
    def value(self,z):return Jet([p.value(z) for p in self.v])
    def zero(self,n=None):return all(p.zero() for p in self.v[:n])
    def compose(self,x):
        out=jet(0)
        for q in self.v[::-1]:out=out*x+q
        return out

def setup(bval):
    global b,h,ad,V,z,k3,minus,quadratic,k0,rho,L,B,g,modulus
    b=bval
    if not 0<b<=1:raise ValueError("b must be in (0,1]")
    h=(1+b)/2;ad=b/h
    k3=-(1+b)*(b+2)**2/16
    k2=(b+2)*(2+3*b)/16
    t=P([0,1])
    polynomial=-b/16+k2*t**2+k3*t**3
    candidates=[m for m,_ in polynomial.factor()[1] if m[0]*m[m.degree()]*(-1)**m.degree()<0]
    assert len(candidates)==1
    modulus=candidates[0]
    minus=loc(t);V=Laurent({1:P([1])});z=minus+V
    k0=-b/16+k2*z**2+k3*z**3
    quadratic=V**2+(3*minus+k2/k3)*V+3*minus**2+2*minus*k2/k3
    assert (k0-k3*V*quadratic).zero()
    rho=1+b*z**2; L=z**2*(1-z)*(1-b*z)
    B=h*z**2-rho/4
    g=1-b*(1+2*b)*z**2+2*b*(1+b)*z**3
    assert (h**2*L*(1-ad/4)**2-b*B**2-k0).zero()

def residual(f,o,U):
    # Full inverse stream numerator after clearing sigma^2.
    w=f.dp();j=f.dz()
    s=f*(2-f);st=2*(1-f)
    sig=1+b*z*z*(1-s)
    c=1-ad*s*o
    A=h*z*z-rho*o
    n=h*h*L*c*c-b*s*A*A
    nt=-st*(2*h*b*L*c*o+b*A*A)
    nz=h*h*L.dz()*c*c-4*b*z*s*A*(h-b*o)
    no=2*b*s*(rho*A-h*L*c)
    R=n*sig*(L*(-j.dz()*w*w+2*j*w*w.dz()-j*j*w.dp())-s*w.dp())
    R+=w*w*(s*(nt*sig+n*b*z*z*st)-L*j*(nz*sig-n*2*b*z*(1-s)))
    R+=Q(1,2)*no*o.dp()*sig*(s+L*j*j)*w+b*sig**3*w**3*U.dp()
    return R
def build(bval,n):
    global N
    if n<1:raise ValueError("need at least one pair of coefficients")
    setup(bval)
    N=2*n+1
    f=Jet([1,g]);o=Jet([Q(1,4)]);U=Jet([Q(1,32)]);H=Jet([Q(-1,4)])
    C=b*(rho*B-h*L*(1-ad/4))*g
    D=b*g**3
    c0,c1=C.reduce();d0,d1=D.reduce()
    invdet=inv((c0*d1-c1*d0)%modulus)
    for i in range(2,N,2):
        R=residual(f,o,U)[i-1]
        r0,r1=(-R/i).reduce()
        u=loc((r0*d1-r1*d0)*invdet)
        v=loc((c0*r1-c1*r0)*invdet)
        o.v[i]=u; U.v[i]=v
        H.v[i]=(-4)*(v-(H*H)[i]/2)
        f.v[i+1]=(R+i*(C*u+D*v)).divide_k()/(i*(i+1))
        assert min(f[i+1].a)==1-i
    assert (H*H-2*U).zero()
    assert residual(f,o,U).zero(N-1)
    for r in [0,1]:
        ff=f.value(r);w=ff.dp();s=ff*(2-ff)
        got=H*(1+b*r*r*(1-s))*w
        expected=(-o if r==0 else (1+b)*o-h)*s
        assert (got-expected).zero(N)
    return f,o,H

def invert(f,z0):
    F=f.value(z0)-1; X=Jet([0,1])
    inv=Jet([0,1/F[1]])
    for i in range(3,N+1,2):
        inv.v[i]=-F.compose(inv)[i]/F[1]
    assert (F.compose(inv)-X).zero()
    assert (inv.compose(F)-X).zero()
    return inv+1

def exact(u):
    return [str(p) for p in u.coeffs()] or ['0']
def encode(a):
    return {str(i):exact(p) for i,p in sorted(a.a.items())}
def dump(f,o,H,z0,given):
    return dict(b=str(b),spin="2*sqrt(b)/(1+b)",radius_ratio=str(z0),
        minimal_polynomial=exact(modulus),generator="t is the unique negative root",
        format="Index into each array by ascending power. Field element arrays are rational coefficients in t. Radial keys are signed exponents of z-t.",
        f_in_p_minus_1=[encode(x) for x in f.v],
        omega_over_d=[exact(x.scalar()) for x in o.v],
        H_over_d=[exact(x.scalar()) for x in H.v],
        p_in_latitude_minus_1=[exact(x.scalar()) for x in given.v])
def root_ball():
    l,r=Q(-1),Q(0)
    assert modulus(l)*modulus(r)<0
    for i in range(ctx.prec-8):
        m=(l+r)/2
        if modulus(m)==0:return arb(m)
        if modulus(m)*modulus(l)>0:l=m
        else:r=m
    return arb((l+r)/2,(r-l)/2)
def show(u,t):
    val=arb(0)
    for x in u.scalar().coeffs()[::-1]:val=t*val+arb(x)
    return val
def tail_value(q,t,x,limit,nfirst,norm):
    # Cauchy's estimate, summing every other term by parity.
    assert 0<=abs(x)<limit
    z=arb(0)
    for u in reversed(q.v):z=arb(x)*z+show(u,t)
    ratio=abs(x)/limit
    rad=norm*ratio**nfirst/(1-ratio**2)
    return z+arb(0,arb(rad).upper())

def enclosures(f,o,H,q,z0,y,T):
    if not __debug__:raise RuntimeError("keep assertions enabled")
    ctx.prec=max(256,16*N+128+max(b.numerator.bit_length(),b.denominator.bit_length()))
    if not abs(y)<=Q(1,5000):raise ValueError("need |p-1| <= 1/5000")
    if not abs(T)<=Q(14,100000):raise ValueError("need |t-1| <= 0.00014")
    t=root_ball();d=arb(b).sqrt()
    def load(u):return d*tail_value(u,t,y,Q(1,2500),N+1,Q(252,1000))
    omega,current=load(o),load(H)
    val=tail_value(f.value(z0),t,y,Q(1,2500),N+2,Q(81,100000))
    direct=tail_value(q,t,T,Q(29,100000),N+2,Q(1,2500))
    result={'t(z,p)':val,'Omega(p)':omega,'I(p)':2*arb.pi()*current,
            'H(p)':current,'dP/dp':-2*arb.pi()*omega*current,
            'p(z,t)':direct}
    if y<0:
        # Even expansion of the normalized product, integrated term by term on [y,0].
        product=o*H
        total=sum((show(product[j],t)*arb(y)**(j+1)/(j+1) for j in range(0,N,2)),arb(0))
        ratio=-2500*y
        tail=Q(252,1000)**2*(-y)*ratio**(N+1)/((N+2)*(1-ratio**2))
        result['power[p,1]']=2*arb.pi()*arb(b)*(total+arb(0,arb(tail).upper()))
    assert all(x.is_finite() for x in result.values())
    return result



def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--b",type=Q,default=Q(1,4),help="b=(a/r_+)^2, a rational in (0,1]")
    parser.add_argument("--pairs",type=int,default=3)
    parser.add_argument("--z",type=Q,default=Q(1,2),help="z=r_+/r")
    parser.add_argument("--json",action="store_true",help="write all exact coefficients to stdout")
    parser.add_argument("--enclose",action="store_true",help="enclose field values including the analytic tails")
    parser.add_argument("--p",type=Q,default=Q(99999,100000),help="flux label, |p-1|<=1/5000")
    parser.add_argument("--t",type=Q,default=Q(99999,100000),help="latitude for an independent direct evaluation, |t-1|<=.00014")
    args=parser.parse_args()
    if args.enclose and args.json:parser.error("use --enclose or --json separately")
    if not 0<=args.z<=1:parser.error("z must lie in [0,1]")
    if not __debug__:parser.error("keep Python assertions enabled")
    f,o,H=build(args.b,args.pairs)
    q=invert(f,args.z)
    if args.enclose:
        print('Series values with analytic remainder bounds, conditional on the band radius proof.')
        print('b, z =',args.b,args.z,' inverse and load label p =',args.p,' independent direct angle t =',args.t)
        for name,v in enclosures(f,o,H,q,args.z,args.p-1,args.t-1).items():
            print(name,v.str(28))
        return
    if args.json:
        print(json.dumps(dump(f,o,H,args.z,q),indent=1))
        return
    ctx.prec=256
    d=arb(b).sqrt()
    t=root_ball()
    print("b =",b,"  a =", (2*d/(1+arb(b))).str(14),"  z =",args.z)
    print("Normalized coefficient field. Negative root of",modulus,"is",t.str(16))
    print("n        Omega[n]           H[n]               f[n+1]             p[n+1]")
    for i in range(0,N,2):
        row=[show(o[i],t)*d,show(H[i],t)*d,show(f[i+1].value(args.z),t),show(q[i+1],t)]
        print(f"{i:<3}"," ".join(f"{x.str(13):>19}" for x in row))
    print("Stream residual zero at all radii through order",N-2)
    print("Both end conditions through order",N-1,"and inverse identities through",N,"verified.")
    print("Entries are coefficients. No truncation error bound is implied.")
if __name__=="__main__":main()

