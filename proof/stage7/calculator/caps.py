#!/usr/bin/env python3
"""Power inside a flux cap, half-speed boundary and inverse transition spin.
Inputs p, b, a and t=1-cos(theta) are rationals or decimal strings.
Use with kerr.py and its data. Requires the results in the finite-spin paper.
"""
from functools import lru_cache
from fractions import Fraction as F
from kerr import (A,Solution,arb,err,exact,sparse,interval,require,ctx)
from flint import arb_poly as P
import numpy as np

@lru_cache(160)
def endpoint_coefficients(i,j,nspin):
    k,pos,c,n=sparse(i,j)
    nt=n//282
    # The horizon trace sums all radial columns, including the constant.
    # The outgoing trace uses just the constant. All additions are integers.
    t=np.zeros((2,nspin,nt),object)
    np.add.at(t[1],(k,pos//282),c)
    use=(pos%282==0)
    np.add.at(t[0],(k[use],pos[use]//282),c[use])
    return t

def power_basis(v):
    u,r=P([1]),P([0,1])
    f=u*int(v[0])+r*int(v[1])
    x=2*r
    for t in v[2:]:
        u,r=r,x*r-u
        f+=r*int(t)
    return f*A(2)**-224

@lru_cache(64)
def panel(s,j):
    l,r,n,*_=s.blocks[j]
    l,r=arb(F(l)),arb(F(r))
    Z=endpoint_coefficients(s.stage,j,len(s.multiplier))
    C=Z.transpose(0,2,1)@s.multiplier
    out=[]
    for q in C:
        t=1+s.b*power_basis(q)
        w=t+(P([(l+r)/(2*(r-l)),A(".5")]))*t.derivative()
        out.extend([t,w])
    return l,r,out

def evaluate(s,y,panel_data):
    l,r,fun=panel_data
    x=(2*y-r-l)/(r-l)
    f,w,g,v=[poly(x) for poly in fun]
    # Dyadic-table error only. The continuum error is added separately.
    f+=err('3e-23');g+=err('3e-23')
    w+=err('1.5e-18');v+=err('1.5e-18')
    p=y*y
    u=w/(f*(2-p*f))
    i=v*(1/(g*(2-p*g))-s.b*p/(1+s.b))
    return f,g,u,i

def ends(s,p):
    p=exact(p)
    j=s.locate(p)
    y=arb(p).sqrt()
    f,g,qo,qi=evaluate(s,y,panel(s,j))
    w=interval((-32*s.M).exp(),(32*s.M).exp())
    if not p:qo=qi=A('.5')
    else:
        E=err(s.M*y.sqrt().sqrt())
        qo+=E;qi+=E
    return f*w,g*w,qo,qi

def gap(s,p):
    x=ends(s,p)
    return x[2]-x[3]

def bracket(fun,l,h,steps=56):
    """Negative on the left and positive on the right. Allow clamped ends."""
    for _ in range(steps):
        m=(l+h)/2
        d=fun(m)
        if d<0:l=m
        elif d>0:h=m
        else:
            u,v=(l+m)/2,(h+m)/2
            changed=False
            if fun(u)<0:l=u;changed=True
            if fun(v)>0:h=v;changed=True
            if not changed:break
    return l,h

def enclose(pair):
    return interval(arb(pair[0]),arb(pair[1]))

def boundary(s,steps=56):
    """Flux in the sub-half-speed band. Zero or one off the transition."""
    a=s.a
    if a<arb('.8942512594049'):return F(0),F(0)
    if a>arb('.9927176022942071'):return F(1),F(1)
    return bracket(lambda p:gap(s,p),F(0),F(1),steps)

def transition(p,steps=56):
    """Spin of the unique half-speed event. p=0 returns the limiting onset."""
    p=exact(p)
    require(0<=p<=1,'p out of range')
    lo=F('.8942512594049');hi=F('.9927176022942071')
    if p==0:return lo,F('.8942512594330')
    if p==1:return F('.9927176022942068'),hi
    return bracket(lambda a:-gap(Solution(a=a),p),lo,hi,steps)

def cap(s,t,end='horizon',steps=56):
    """Return a pair of rational numbers bracketing the flux label at fixed t."""
    t=exact(t)
    require(0<=t<=1,'t out of range')
    require(end in ('horizon','infinity'),'end must be horizon or infinity')
    if t in (0,1):return t,t
    ix=int(end=='horizon')
    return bracket(lambda p:arb(p)*ends(s,p)[ix]-arb(t),F(0),F(1),steps)

@lru_cache(12)
def gauss(n,precision):
    return tuple(A.legendre_p_root(n,k,True) for k in range(n))

def order(j):
    # Each entry dominates the per-panel orders verified by rotation/flux.py.
    return (32,48,80,160,320,1200,1200)[max(0,j-25)]

@lru_cache(192)
def integrate(s,j,right):
    """Integral of 12*y^3*q_o/(q_o+q_i)^2 from panel left to sqrt(right)."""
    T=panel(s,j)
    l,r,_=T
    u=arb(right).sqrt()
    if u==l:return A(0)
    w=(u-l)/2
    m=(l+u)/2
    acc=A(0)
    for t,wt in gauss(order(j),ctx.prec):
        y=m+w*t
        _,_,qo,qi=evaluate(s,y,T)
        acc+=wt*12*y**3*qo/(qo+qi)**2
    return w*acc

def luminosity(s,p=1):
    """Northern power for 0 <= flux label <= p."""
    p=exact(p)
    j=s.locate(p)
    if not p:return A(0)
    z=integrate(s,j,p)
    for k in range(j):
        z+=integrate(s,k,F(s.blocks[k][1])**2)
    # Positive Gauss quadrature allowance plus continuum partial-power bound.
    # 6*sqrt(4/5)*2.4*90*8.2e-27 < 1e-23.
    y=arb(p).sqrt()
    val=A.pi()*s.b/12*(z+err('1e-33')*y+err('1e-23')*y**2*y.sqrt())
    # Independent real bound: (q_o+q_i)^2 >= 4 q_o q_i, q_i > .49.
    return val.intersection(interval(A(0),A.pi()*s.b*arb(p)**2/arb('3.92')))

def cap_power(s,bounds):
    lo,hi=bounds
    require(0<=lo<=hi<=1,'bad cap bracket')
    if lo==hi==1:return s.global_values()['P_N']
    return luminosity(s,lo).union(luminosity(s,hi))

if __name__=='__main__':
    import argparse
    parser=argparse.ArgumentParser(description=__doc__)
    kind=parser.add_mutually_exclusive_group(required=True)
    kind.add_argument('--a');kind.add_argument('--b')
    kind.add_argument('--transition',metavar='P',help='spin where label P is at half speed')
    query=parser.add_mutually_exclusive_group()
    query.add_argument('--p',help='fixed upper label')
    query.add_argument('--t',help='cap at t = 1 - cos(theta)')
    parser.add_argument('--end',choices=['horizon','infinity'],default='horizon')
    args=parser.parse_args()
    if args.transition is not None:
        if args.t or args.p:parser.error('transition takes a flux label only')
        print('Limiting onset spin' if exact(args.transition)==0 else 'Half-speed spin',
            enclose(transition(args.transition)).str(20))
    else:
        s=Solution(a=args.a,b=args.b)
        if args.p is not None:
            print('Fixed upper label')
            cut=exact(args.p),exact(args.p)
        elif args.t is not None:
            print('Fixed cap at',args.end)
            cut=cap(s,args.t,args.end)
        else:
            print('Region below half the horizon rate')
            cut=boundary(s)
        binpow=cap_power(s,cut)
        print('Upper flux label',enclose(cut).str(20))
        print('Northern power inside',binpow.str(20))
        print('Share of northern power',(binpow/s.global_values()['P_N']).str(20))

