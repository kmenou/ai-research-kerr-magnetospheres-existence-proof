#!/usr/bin/env python3
"""Interval evaluator for the four finite-spin, signed, northern solutions.

Use Python 3.11+, NumPy and python-flint. The mathematical enclosure is
conditional on the finite-spin proof. See README.md and the derivation.
"""
import argparse
import hashlib
import json
import sys
import zlib
from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path

import numpy as np
from flint import arb as A, fmpq,ctx

HERE=Path(__file__).resolve().parent
DATA=HERE/'data'
ctx.prec=max(320,ctx.prec)
SCALE=128
SETTINGS={
    6:(F(3,73),F(7,37),'1.7e-15'),
    3:(F(71*13,200*27+71*13),F(71*27,200*13+71*27),'2e-15'),
    4:(F(3,8),F(5,8),'2.25e-15'),
    5:(F(89,143),F(89,113),'5.1e-15')
}

def exact(x):
    if isinstance(x,F):return x
    return F(str(x))
def arb(x):
    if isinstance(x,A):return x
    u=exact(x)
    return A(fmpq(u.numerator,u.denominator))
def err(x):return A(0,arb(x).abs_upper())
def require(cond,message):
    if not cond:raise ValueError(message)
def checkfile(name):
    hashes=json.loads((HERE/'hashes.json').read_text())
    blob=(DATA/name).read_bytes()
    require(hashlib.sha256(blob).hexdigest()==hashes[name],name+' digest differs')
    return json.loads(blob)
def basis(x,m):
    return np.array([x.chebyshev_t(i) for i in range(m)],dtype=object)
def diff(x,m):
    return np.array([A(0)]+[i*x.chebyshev_u(i-1) for i in range(1,m)],dtype=object)
def fold(values,coef):
    return sum((a*b for a,b in zip(values,coef)),A(0))
def fixed(x):
    n=int((x.mid()*2**SCALE + A('.5')).floor().unique_fmpz())
    require(abs(x-A(n)*A(2)**-SCALE)<A(2)**(1-SCALE),
            'resolution of spin insufficient, increase ctx.prec')
    return n
def interval(l,h):
    return l.union(h)
def inrange(i,b=None,a=None):
    lo,hi,_=SETTINGS[i]
    if b is not None:return lo<=b<=hi
    return a>0 and 4*lo/(1+lo)**2<=a*a<=4*hi/(1+hi)**2

@lru_cache(10)
def sparse(i,k):
    m=checkfile(f'table{i}.json')
    require(m['stage']==i and m['bits']==96 and m['width']==14,'bad table')
    l,r,n,off,L,sha=m['blocks'][k]
    with (DATA/f'table{i}.bin').open('rb') as f:
        f.seek(off)
        block=f.read(L)
    require(hashlib.sha256(block).hexdigest()==sha,'panel digest differs')
    T=np.frombuffer(zlib.decompress(block),np.uint8).reshape(m['width'],-1)
    ncol=(n+1)*282
    require(T.shape[1]==ncol*m['n'],'bad block dimensions')
    pos=np.flatnonzero(T.any(axis=0))
    z=np.zeros(len(pos),object)
    for row in T[::-1]:
        z=(z<<8)+row[pos].astype(object)
    coeff=(z>>1)^(-(z&1))
    return pos//ncol,pos%ncol,coeff,ncol

class Solution:
    """Pass either spin a or the rational parameter b. Decimal strings are exact."""
    def __init__(self,a=None,b=None,stage=None):
        require(ctx.prec>=260,'set flint.ctx.prec >=260')
        require((a is None)!=(b is None),'specify either a or b')
        a=exact(a) if a is not None else None
        b=exact(b) if b is not None else None
        options=[i for i in SETTINGS if inrange(i,b,a)]
        require(bool(options),'outside the constructed interval. Use 3/73 <= b <= 89/113')
        self.stage=i=stage if stage is not None else options[0]
        require(i in options,'stage not defined at this spin')
        if b is not None:
            self.b=arb(b)
            self.a=2*self.b.sqrt()/(1+self.b)
        else:
            self.a=arb(a)
            self.b=(self.a/(1+(1-self.a**2).sqrt()))**2
        self.e=(1-self.b)/(1+self.b)
        self.rp=1+self.e
        self.d=self.b.sqrt()
        self.Oh=self.d/2
        self.M=arb(SETTINGS[i][2])
        self.meta=m=checkfile(f'table{i}.json')
        g=arb(m['gamma'])
        self.scale=arb(m['scale'])
        self.varpi=(self.b-g*(1-self.b))/(self.b+g*(1-self.b))/self.scale
        self.bprime=2*g*self.scale/(1+g+(g-1)*self.scale*self.varpi)**2
        self.modes=basis(self.varpi,m['n'])
        self.multiplier=np.array([fixed(v) for v in self.modes],object)
        self.blocks=m['blocks']

    @lru_cache(16)
    def weights(self,j):
        k,pos,c,n=sparse(self.stage,j)
        b=np.zeros(n,object)
        np.add.at(b,pos,self.multiplier[k]*c)
        # Integers remain exact until multiplication by 2^(-224).
        return b.reshape(-1,282)

    def global_values(self):
        i=self.stage
        h=checkfile(f'power{i}.json')
        require(h['bits']==128 and h['stage']==i,'bad luminosity data')
        c,d,r=h['arrays']
        basis0=basis(self.varpi,len(c))
        q=[fold(basis0,v)*A(2)**-128 for v in (c,d,r)]
        ek,ep,ed={3:('4e-12','6.1e-24','9e-14'),
                  4:('6e-12','7.1e-24','1.1e-7'),
                  5:('2.1e-11','8.1e-24','1.1e-9'),
                  6:('1.1e-7','1.1e-18','1.1e-5')}[i]
        k,E,dE=[v+err(s) for v,s in zip(q,[ek,ep,ed])]
        P=A.pi()*self.b*E/12
        dadb=(1-self.b)/(self.d*(1+self.b)**2)
        dPda=A.pi()*(E+self.b*dE/self.bprime)/(12*dadb)
        return {'a':self.a,'b':self.b,'e':self.e,'r_plus':self.rp,'Omega_H':self.Oh,
                'P_N':P,'12 P_N/(pi b)':E,'dP_N/da':dPda,'axis slope kappa':k}

    def locate(self,p):
        require(0<=p<=1,'label p must be in [0,1]')
        return next(k for k,(_,r,*rest) in enumerate(self.blocks) if p<=F(r)**2)

    def line(self,p):
        return Line(self,exact(p))

    def radius(self,r):
        if r in ('horizon','H','h'):return self.rp,True
        if r in ('inf','infinity'):return None,False
        u=arb(r)
        require(u>self.rp,'use "horizon" or a radius strictly larger than r_plus')
        return u,False

    def invert(self,r,t,iters=54):
        """Enclose p for a fixed t=1-cos(theta). Uses monotonicity and signs."""
        t=exact(t)
        require(0<=t<=1,'t must be in [0,1]')
        self.radius(r)
        if t in (0,1):return arb(t)
        tt=arb(t)
        lo,hi=F(0),F(1)
        # The upper profile is close to t, but no guess is needed.
        for _ in range(iters):
            a=(lo+hi)/2
            v=self.line(a).point(r,brief=True)['t']
            if v>tt:hi=a
            elif v<tt:lo=a
            else:
                # Uncertain sign. Retain both old bounds or improve by quartiles.
                l,h=(lo+a)/2,(a+hi)/2
                improved=False
                if self.line(l).point(r,brief=True)['t']<tt:lo=l;improved=True
                if self.line(h).point(r,brief=True)['t']>tt:hi=h;improved=True
                if not improved:break
        return interval(arb(lo),arb(hi))

class Line:
    """Precontract the angular and spin directions once for all radii."""
    def __init__(self,sol,p):
        self.sol=sol
        self.p=arb(p)
        self.y=y=self.p.sqrt()
        self.p_exact=p
        j=sol.locate(p)
        l,r,n,*_=sol.blocks[j]
        # Convert binary64 dyadic panel limits exactly
        l,r=arb(F(l)),arb(F(r))
        Y=(2*y-r-l)/(r-l)
        phi=basis(Y,n+1)
        w=phi+(y/(r-l))*diff(Y,n+1)
        coeff=sol.weights(j)
        factor=A(2)**-224
        self.U=(phi @ coeff)*factor
        self.W=(w @ coeff)*factor
        self.target_slope=sol.M*y.sqrt().sqrt()
        self.f0,self.w0,self.qo=self.reference(A(0),A(0),None)
        self.fi,self.wi,self.qi=self.reference(A(1),sol.b/(1+sol.b),np.array([A(1)]*281,object))
        self.qo+=err(self.target_slope)
        self.qi+=err(self.target_slope)
        if p==0:self.qi=self.qo=A('.5')
        self.L=sol.Oh/(self.qo+self.qi)
        self.O=self.L*self.qo
        self.H=-self.p*self.L

    def reference(self,X,beta,basis_x):
        u,w=self.U[0],self.W[0]
        if basis_x is not None:
            u+=X**2*fold(self.U[1:],basis_x)
            w+=X**2*fold(self.W[1:],basis_x)
        F0=1+self.sol.b*u+err('3e-23')
        w0=1+self.sol.b*w+err('1.5e-18')
        q0=w0*(1/(F0*(2-self.p*F0))-beta*self.p)
        return F0,w0,q0

    def loads(self):
        return {'p':self.p,'Omega':self.O,'Omega/Omega_H':self.O/self.sol.Oh,
                'H_pol':self.H,'I':2*A.pi()*self.H,'dP_N/dp':-2*A.pi()*self.O*self.H}

    def point(self,r,brief=False):
        s=self.sol
        R0,horizon=s.radius(r)
        far=R0 is None
        if far:
            X=A(0);be=A(0);K0=A(0);ar=A(0)
            phi=None
        else:
            R=R0**2+s.a**2
            Delta=A(0) if horizon else (R0-s.rp)*(R0-1+s.e)
            X=A(1) if horizon else s.rp/R0
            v=X.root(8)
            phi=basis(2*v-1,281)
            be=s.a**2/R
            K0=Delta/R**2
            ar=s.a/R
        F0,w0,q0=self.reference(X,be,phi)
        F1=F0*err_exp(32*s.M)
        p=self.p
        t=F1*p
        if self.p_exact==1:t=F1=A(1)
        q=q0+err(self.target_slope)
        if self.p_exact==0:q=A('.5')
        S=F1*(2-t)
        h=1-be*p*S
        c=1-s.a*p*S*self.O
        K=K0*c*c/S-p*(ar-self.O)**2
        result={'t':t,'t/p':F1,'p_t':h/(S*q),'q':q,'K':K}
        if brief:return result
        result['theta_rad']=2*(t/2).sqrt().asin()
        if not far:result['r']=R0
        if not (horizon or far):
            V=fold(self.U[1:],phi)
            Vv=fold(self.U[1:],diff(2*v-1,281))*2
            G=2*V+v*Vv/8+err('2e-18')
            Fz=-s.b*X**2*(Delta.sqrt()/R0)*G
            C0=(1/(F0*(2-p*F0))-p*be)*Fz
            betaz=-2*R0*be*Delta.sqrt()/R
            C=C0+err(8*s.M/arb('.005'))+betaz*(t-p*F0)
            result['p_r']=-p*C/(Delta.sqrt()*q)
            calR=1+p*S*C*C/(h*h)
            result['F_ab F^ab / 2']=(K*calR+p*self.L**2*q*q)/(K0*R**2*S*q*q)
        return result

    def crossings(self,steps=60):
        require(self.p_exact>0,'polar axis is a limit, use p>0 for two crossings')
        # corotation point is strictly between the crossings
        s=self.sol
        r0=(s.a/self.O-s.a**2).sqrt().mid()
        require(r0>s.rp and self.point(r0,True)['K']>0,'interior sign unresolved')
        upper=2*r0
        for _ in range(4096):
            if self.point(upper,True)['K']<0:break
            upper*=2
        else:raise ArithmeticError('outer bracket not located')
        def bisect(l,h,sign):
            for _ in range(steps):
                m=((l+h)/2).mid()
                if not (m>s.rp):break
                f=sign*self.point(m,True)['K']
                if f>0:h=m
                elif f<0:l=m
                else:
                    improved=False
                    u,v=((l+m)/2).mid(),((m+h)/2).mid()
                    if u>s.rp and sign*self.point(u,True)['K']<0:
                        l=u;improved=True
                    if sign*self.point(v,True)['K']>0:
                        h=v;improved=True
                    if not improved:break
            return interval(l,h)
        return {'r_inner':bisect(s.rp,r0,1),'r_outer':bisect(r0,upper,-1)}

def err_exp(x):return interval((-x).exp(),x.exp())

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    spin=ap.add_mutually_exclusive_group(required=True)
    spin.add_argument('--a',help='positive spin')
    spin.add_argument('--b',help='parameter in [3/73,89/113]')
    angle=ap.add_mutually_exclusive_group()
    angle.add_argument('--p',help='flux label in [0,1]')
    angle.add_argument('--t',help='1-cos(theta) in [0,1]')
    ap.add_argument('--r',default='2',help='radius, horizon, or infinity')
    ap.add_argument('--crossings',action='store_true')
    ap.add_argument('--stage',type=int,help='optional overlap check, instance 3,4,5 or 6')
    args=ap.parse_args()
    s=Solution(args.a,args.b,args.stage)
    report=s.global_values()
    if args.t is not None:report['p at requested t']=s.invert(args.r,args.t)
    if args.p is not None:
        f=s.line(args.p)
        report.update(f.loads())
        report.update(f.point(args.r))
        if args.crossings:report.update(f.crossings())
    elif args.crossings:ap.error('--crossings requires --p')
    print(f'Finite-spin signed hemisphere, stage {s.stage}. Bounds subject to the proof.')
    for k,v in report.items():
        print(f'{k:<20} {v.str(21)}')

if __name__=='__main__':main()

