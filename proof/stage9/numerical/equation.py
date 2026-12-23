"""F = 1+b U, t=p F, U=u(y)+X^2 V(v,y), X=v^s, p=y^2.
sigma^2 * (-w^3/(b p)) * direct stream numerator divided by X^2.
All arguments may be scalars or arrays.
"""
class Quot:
    """Q(a,h) = a + X^2 h retaining the divided difference h."""
    __array_priority__=1001
    def __init__(self,X2,a,h):
        self.x=X2
        self.a=a
        self.h=h
        self.v=a+X2*h
    def __add__(self,t):
        if isinstance(t,Quot):return Quot(self.x,self.a+t.a,self.h+t.h)
        return Quot(self.x,self.a+t,self.h)
    __radd__=__add__
    def __neg__(self):return Quot(self.x,-self.a,-self.h)
    def __sub__(self,t):return self+-t
    def __rsub__(self,t):return (-self)+t
    def __mul__(self,t):
        if isinstance(t,Quot):return Quot(self.x,self.a*t.a,self.v*t.h+self.h*t.a)
        return Quot(self.x,self.a*t,self.h*t)
    __rmul__=__mul__
    def __pow__(self,n):
        if n==2:return self*self
        if n==3:return self*self*self
        raise ValueError(n)
    def __truediv__(self,t):return Quot(self.x,self.a/t,self.h/t)
def loads(b,p,u,w,t,U,W,T):
    # Angular rows u, w=(1+dot)u, t=partial_p w at outer end, U etc. inner end.
    def L(u,w,t,B):
        F=1+b*u; f=p*F; q=1+b*w
        C=F*(2-f); S=1+B*(1-p*C)
        c=2*(1-f)*q
        return C*(1+B)/(q*S), c/C-1+B*p*c/S-b*p*t/q
    A,Ap=L(U,W,T,b)
    B,Bp=L(u,w,t,0)
    q=A/(A+B)
    O=q/2
    Om=O*(1-q)*(Ap-Bp)
    l=O*B
    l1=l*((1-q)*Ap+q*Bp)
    return O,Om,l,l1
def evaluate(b,X,p,u,wu,tu,V,W,T,B,Bw,J,U,Wi,Ti,info=False):
    # u,wu,tu is outer end
    # U,Wi,Ti is inner end
    # B=(2+X d_X)V, Bw=(2+X d_X)W, J=(1+X d_X)B
    O,O1,L,L1=loads(b,p,u,wu,tu,U,Wi,Ti)
    X2=X*X
    h=(1+b)/2; M=(1-X)*(1-b*X)
    def Q(a,x):return Quot(X2,a,x)
    F=Q(1+b*u,b*V);w=Q(1+b*wu,b*W); Tq=Q(tu,T)
    t=F*p; C=F*(2-t); s=C*p
    R=Q(1,b)
    sig=Q(1,b*(1-t.v)**2)
    A=Q(0,M)
    rB=Q(-O,h-b*O)
    c=1-s*(b*O/h)
    N=A*(h*h)*c**2-s*b*rB**2
    kt=2*(1-t)*((-rB**2-A*c*(2*h*O))*sig+Q(0,N.v))
    ko=C*sig*(R*rB-A*c*h)
    kx=(h*h*(2-3*(1+b)*X+4*b*X2)*c.v**2-4*b*s.v*rB.v*(h-b*O))*sig.v-2*b*(1-t.v)**2*N.v
    D=C+Q(0,p*X2*M*b*b*B*B)
    G=sig*N*D*Tq-w*((C*kt)*w+ko*D*O1)-(sig*w)**3*L*(L+L1)
    radial=M*w.v*(sig.v*N.v*(w.v*J-2*b*X2*B*Bw)+w.v*X2*kx*B)
    result=G.h+radial
    if not info:return result
    return result,locals()

