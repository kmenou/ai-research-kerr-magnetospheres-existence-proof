"""Enclose coefficient masses for all three independent Chebyshev coordinates."""
from source import *
from pilot import choose

def safe(P):
    # Positive combinations of fewer than 25000 binary64 inputs, with at
    # most 300 steps to make the weights. No subtraction or underflow.
    v=P*(1+1.e-9)
    assert np.isfinite(v).all() and v.min()>1.e-110
    return v
def sums(A,w):
    return safe((A*w[:A.shape[-1]]).sum(axis=(-1,-2)))
def lines(c,g,T):
    H=masses(T)
    extra=masses(extras(c,g,T))
    r=np.cumprod(np.r_[1.,np.full(extra.shape[-1]-1,17/16)])
    d=np.cumprod(np.r_[1.,np.full(extra.shape[-1]-1,1.035)])
    u=np.cumprod(np.r_[1.,np.full(extra.shape[-1]-1,1.033)])
    B=sums(H,r)
    data=np.r_[B[[0,1,9,10,3,4,6]],sums(extra[:2],r),sums(H,u),sums(extra[2:],d),B[[2,11]]]
    # indices 0..8 affine, 9..20 residual, 21-22 polar, 23..28 v^s rows, 29..30 traces
    if c.l:data[[21,22,25,29,30]]/=c.l
    return data,H
def one(M,G,i):
    t=perf_counter()
    c=M.panels[i]
    modes=[];z=None
    for b in G:
        T=jet(c,b[c.sl])
        V,H=lines(c,b[c.sl],T)
        modes.append(V)
        if z is None:z=H
        else:z+=H
    modes=np.array(modes)
    assert modes.shape==(len(G),31)
    # radial and angular tails with no spin interpolation.
    z=safe(z)
    Q=[af(P if 3<=k<=8 else P[:,:1]) for k,P in enumerate(z)]
    rad,ang=[totals(M,Q,c,d,rd(radii[-1]),upper=rd('.425')) for d in [True,False]]
    n,m,alias=choose(c,rad,ang)
    work.joinpath(f'coeff{i}.json').write_text(json.dumps([n,m,alias,modes.tolist()])+'\n')
    print('panel',i,n,m,'alias',alias,'summed',' '.join('%.2g'%v for v in modes.sum(axis=0)),round(perf_counter()-t,2),flush=True)
def modes():
    v=[];args=[]
    for i in range(31):
        n,m,alias,V=json.loads(work.joinpath(f'coeff{i}.json').read_text())
        args.append((n,m,alias))
        v.append(V)
    w=np.transpose(np.array(v,float),(1,0,2))
    assert w.shape==(meta()['n'],31,31) and w.min()>0 and np.isfinite(w).all()
    return args,af(w)
def geometry(T,ret):
    b0,b1=bfun(-1),bfun(1)
    print('b',b0.str(20),b1.str(20),'spin',*[(2*b.sqrt()/(1+b)).str(20) for b in [b0,b1]])
    assert rd('.145')<b0<b1<rd('.425')
    def show(label,v):
        print(label,*['%.4g'%float(x) for x in v.max(axis=0)],flush=True)
    for r in (ret,ret+2,ret+4):show('tail%d'%r,T[r:].sum(axis=0)[:,:9])
    for h in ['1','1.03','1.08','1.15']:
        R=rd(h)
        U=T*np.array([R**k for k in range(len(T))])[:,None,None]
        show('ellipse'+h,U.sum(axis=0))
    for d in (1,2):show('derivative'+str(d),(T*np.array([a(k)**(2*d) for k in range(len(T))])[:,None,None]).sum(axis=0))
    v=b1*T.sum(axis=0)
    print('polar Fp,wp',*[v[:,k].max().str(7) for k in [21,22]])
    return T[ret:].sum(axis=0)[:,:9]
if __name__=='__main__':
    ctx.prec=498
    M,j=start()
    if sys.argv[1]=='calc':
        t=perf_counter()
        G=load(M);print('loaded',round(perf_counter()-t,2),flush=True)
        for i in list(map(int,sys.argv[2:])) or range(31):
            one(M,G,i)
        print('total',round(perf_counter()-t,3),flush=True)
    else:
        geometry(modes()[1],int(sys.argv[2]))


def displacement(T):
    n=len(T)
    w=np.array([rd('1.16')**k for k in range(n)],object)
    d=np.array([a(k)**2 for k in range(n)])*w
    P,Q=[(x[:,None,None]*T).sum(axis=0).max(axis=0) for x in [w,d]]
    # upper bounds as used in the transport proof
    checks={0:(.16,.05),1:(.16,.05),2:(1.14,.16),3:(1.14,.33),
            4:(28,None),5:(28,None),21:(7.5,None),23:(1.14,.16),
            24:(1.14,.33),26:(1.25,None),27:(1.85,None),28:(1.85,.32)}
    for k,(p,q) in checks.items():
        print('spin row',k,P[k].str(10),Q[k].str(10))
        assert P[k]<rd(str(p))
        if q is not None:assert Q[k]<rd(str(q))
    print('derivative data checked')

