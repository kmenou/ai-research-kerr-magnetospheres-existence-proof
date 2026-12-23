"""Interval lower bound for d/dvarpi (12P/pi b), in units of b."""
from ratio import grid
from source import *
from observable import traces,basis
def rows(P,h,centres,order):
    """Interval image on each cell, acting in the first index."""
    V=chebP(len(P)-1,(1+centres)/2)[0]
    Q=mul(V,P)
    R=a(0,h.upper())
    for k in range(1,order+1):
        P=cder(P)/k
        Q+=R*(mul(V,P) if k<order else abs(P).sum(axis=0))
        R*=h
    return Q
def test(Y,T):
    assert Y>=4 and T>=8 and chart in 'ABCDEFG'
    M,n=start()
    f=traces(M)
    s=grid(T);q=s+a(0,(a(1)/T).upper())
    c0,s0=param()
    b=bfun(q)
    lam=4*s0/(1-(s0*q)**2)
    J=np.full(T,a(0))
    mo=mi=a(0)
    for k,r in enumerate(M.panels):
        m=max(4,(Y >> max(len(M.panels)-1-k,0)))
        z=grid(m)
        y=(rd(r.r+r.l)+rd(r.r-r.l)*z)/2
        h=rd(r.r-r.l)/(2*m)
        p=(y+a(0,h.upper()))[:,None]**2
        A=basis(r,f)
        B=A.transpose(2,0,1).reshape(n,-1)
        R=rows(np.hstack((B,cder(B))),a(1)/T,s,5)
        H=rows(R.reshape(T,8,r.n+1).transpose(2,1,0).reshape(r.n+1,-1),a(1)/m,z,4)
        F,W,G,L,U,V,X,Z=H.reshape(m,8,T).transpose(1,0,2)
        def trace(f,w,u,v,inner):
            f=1+f;w=1+w
            beta=b/(1+b) if inner else a(0)
            dbeta=lam/(1+b)**2 if inner else a(0)
            R=f*(2-p*f)
            q=w*(1/R-p*beta)
            dq=(v*(1/R-p*beta)-2*w*(1-p*f)*u/R**2)/b-w*p*dbeta
            return q,dq
        qo,vo=trace(F,W,U,V,False)
        qi,vi=trace(G,L,X,Z,True)
        Q=qo+qi
        J+=(((qi-qo)*vo-2*qo*vi)/Q**3*(3*((y+h)**4-(y-h)**4))[:,None]).sum(axis=0)
        mo=max(mo,max(x.abs_upper() for x in (qi-qo).flat))
        mi=max(mi,max(x.abs_upper() for x in (vo-vi).flat))
    print(chart,'lower',min(x.lower() for x in J).str(9),'slope difference',mo.str(6),'change',mi.str(6),flush=True)
    assert all(x>rd('.40') for x in J)
if __name__=='__main__':
    ctx.prec=196
    test(*map(int,sys.argv[1:]))
