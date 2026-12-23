"""The wall curvature from the last row at the two equatorial light surfaces."""
from walltrace import *
from critical import err,db
def event(M,n,G):
    # An independent sign test at a rational pair of parameter values.
    t0=rd('.96227718579033410')
    eps=rd('5e-15')
    P=traces_poly(G)
    assert evaluate(P,t0-eps)>rd('3e-17') and evaluate(P,t0+eps)<rd('-3e-17')
    t=t0+err(eps)
    b=bfun(t);h0=(1+b)/2;rp=1/h0;d=b.sqrt();a0=d*rp
    H=d/2;om=H/2;c=1-a0*om
    q0=1+b*P[0](t)
    assert q0>rd('1.05')
    z,w=[x(t) for x in P]
    zt,wt=[x.derivative()(t) for x in P]
    i=(1+b*w)/(1+b)
    op=db(t)*z+b*zt
    ip=(db(t)*(w-i)+b*wt)/(1+b)
    slope=(i*op-q0*ip)/(q0+i)**2
    # The sharper integrated pressure bound applies at the event.
    sa=db(t)*(1-b)/((1+b)**2*d)
    slope_error=rd('.000003')
    Wa=(slope+err(slope_error))/sa
    print('parameter slope',slope.str(22),'spin slope',Wa.str(16),'outer slope',q0.str(22))
    co=mul(np.array([[t.chebyshev_t(k) for k in range(n)]],object),G)[0]
    def K(X):
        r=rp/X
        R=r*r+a0*a0
        return (R-2*r)*c*c-(a0-om*R)**2
    def row(near):
        l,r=(rd('.75'),rd('.8')) if near else (rd('.30'),rd('.34'))
        s=1 if near else -1
        assert s*K(l)>0 and s*K(r)<0
        for j in range(72):
            mid=(l+r)/2
            if s*K(mid).mid()>0:l=mid
            else:r=mid
        m=(l+r)/2
        u=rd('8e-15')
        assert K(m-u)*s>0 and K(m+u)*s<0
        X=m+err(u)
        r=rp/X;R=r*r+a0*a0
        S=(R-2*r).sqrt()
        alpha=S/R;chi=(r-1)/S-2*r*alpha
        beta=a0*a0/R;h=1-beta
        J=rd('1.1875') if near else rd('.84375')
        assert abs((S*S-J*J)/(S*S+J*J))>rd('.78')
        assert abs(chi)<1
        v=X.sqrt().sqrt().sqrt()
        V=np.array([(2*v-1).chebyshev_t(j) for j in range(len(co)-1)],object)
        T=co[1:]
        # w=1+b[u+X^2 sum T_j(2v-1)]. Differentiate at fixed label.
        f=(V*T).sum()
        fw=(V*cder(T)).sum()*v/4+2*f
        w=1+b*(co[0]+X*X*f)+err(rd('1e-13'))
        wp=-b*X*(1+b*X*X)*alpha*fw/h0+err(rd('3e-11'))
        Q=w*h
        B=a0/R-om
        V0=2*chi*alpha**2*c*c+4*r*alpha*a0/R*B
        L=(B-a0*alpha**2*c)/Q**2
        Z=(-V0*wp/h+2*alpha**2*c*(2-c)*w/h)/Q
        print('inner' if near else 'outer','X,w,wprime,coefficients',*[q.str(21) for q in [X,w,wp,L,Z]])
        return L,Z
    Li,Ti=row(True);Lo,To=row(False)
    assert Li>0 and Lo<0
    R=(Ti-To)/(H*(Li-Lo))
    print('curvature lower upper',R.lower().str(24),R.upper().str(24))
    assert rd('.2011')<R<rd('.2013')
    T=(-2*Wa/R).sqrt()
    q0=q0+err(rd('1e-13'))
    print('strip width lower upper',T.lower().str(15),T.upper().str(15))
    print('power width lower upper',(2*H*H*a.pi()/2/(2*q0)*T).lower().str(15),(2*H*H*a.pi()/2/(2*q0)*T).upper().str(15))
    assert rd('4.26')<T<rd('4.29')
    print('onset tests passed')
if __name__=='__main__':
    ctx.prec=385
    M,n=start()
    event(M,n,readwall(M))

