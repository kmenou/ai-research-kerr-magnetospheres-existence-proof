"""Uniform final interval. Freeze the lowest chart value and scale it with b."""
from continuum import *
def deg():
    # physical polynomial with b and all twelve rows linear in t
    w=Major(AP([a(0),a(1)]))
    v=Major(a(1))
    q=poly(w,v,v,*([w]*12))
    # Constant cancellations do not survive unsigned majorization, but
    # the vanishing at t=0 follows directly from the signed polynomial.
    return len(q.f)-1
def check(M):
    # the terminal chart has already passed its mass test
    args,U=modes()
    d0=dfun(-1)
    n=deg()
    assert n==30
    print('d0',d0.str(30),'degree at most',n,flush=True)
    L=lebesgue(n)
    G=load(M)
    h=combine(encode([a((-1)**k) for k in range(len(G))]),G)
    del G
    out=np.full((count(),6,len(radii)),a(0),object)
    t0=perf_counter()
    for j,t in enumerate(nodes(n)):
        assert 0<t<1
        g=combine(encode([t]),h[None])
        b=d0*d0*t
        for i,c in enumerate(M.panels):
            p=jet(c,g[c.sl])
            R=row(c,p,b,*args[i])[2]
            for k,x in enumerate(R):
                for l,r in enumerate(x):
                    q=(rd(r)/t).upper()
                    out[i,k,l]=max(out[i,k,l],q)
        print('sample',j,t.str(10),'elapsed',round(perf_counter()-t0,2),flush=True)
    ctx.prec=233
    h,r,A,B=integ(out*L,mesh(a(0),d0**2),'.077',blo=a(0),cr=('40','40'))
    h=h/d0.sqrt()
    print('terminal norms',h.str(16),r.str(16),flush=True)
    print('contributions',' '.join('%.3g'%float((v/d0).sqrt()) for v in A),flush=True)
    assert h<rd('3.5e-25') and r<rd('5e-16')
    print('uniform terminal check passed')
if __name__=='__main__':
    ctx.prec=512
    M,n=start()
    check(M)

