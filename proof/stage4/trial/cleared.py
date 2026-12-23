"""Polynomial numerator of the residual after signed loads."""
import sys
sys.path.insert(0,'../numerical')
from equation import Quot

def make_loads(b,p,u,wu,tu,U,Wi,Ti):
    fo=1+b*u;fi=1+b*U
    wo=1+b*wu;wi=1+b*Wi
    Co=fo*(2-p*fo); Ci=fi*(2-p*fi); Si=1+b*(1-p*fi)**2
    Cod=2*(1-p*fo)*wo-Co;Cid=2*(1-p*fi)*wi-Ci;Sid=-2*b*p*(1-p*fi)*wi
    A=Ci*wo*(1+b);B=Co*wi*Si
    Ad=(Cid*wo+Ci*b*p*tu)*(1+b)
    Bd=Cod*wi*Si+Co*b*p*Ti*Si+Co*wi*Sid
    D=(A+B)/4;Dd=(Ad+Bd)/4
    O=A/8
    O1=(Ad*D-A*Dd)/8
    L=Ci*Co*(1+b)/8
    Ld=(Cid*Co+Ci*Cod)*(1+b)/8
    L2=L*((L+Ld)*D-L*Dd)
    return D,O,O1,L2

def poly(b,X,p,u,wu,tu,V,W,T,B,Bw,J,U,Wi,Ti):
    D,O,O1,L2=make_loads(b,p,u,wu,tu,U,Wi,Ti)
    X2=X*X
    h=(1+b)/2; M=(1-X)*(1-b*X)
    def Q(a,x):return Quot(X2,a,x)
    F=Q(1+b*u,b*V);w=Q(1+b*wu,b*W);Tq=Q(tu,T)
    t=F*p; C=F*(2-t); s=C*p
    R=Q(1,b)
    sig=Q(1,b*(1-t.v)**2)
    A=Q(0,M)
    rB=Q(-O,h*D-b*O)
    c=-s*(b*O)+h*D
    N=A*c**2-s*b*rB**2
    kt=2*(1-t)*((-rB**2-A*c*(2*O))*sig+Q(0,N.v))
    ko=C*sig*(R*rB-A*c)
    kx=((2-3*(1+b)*X+4*b*X2)*c.v**2-4*b*s.v*rB.v*(h*D-b*O))*sig.v-2*b*(1-t.v)**2*N.v
    D1=C+Q(0,p*X2*M*b*b*B*B)
    G=sig*N*D1*Tq*D-w*((C*kt)*w*D+ko*D1*O1)-(sig*w)**3*L2
    radial=M*w.v*(sig.v*N.v*(w.v*J-2*b*X2*B*Bw)+w.v*X2*kx*B)*D
    return G.h+radial

