"""Bounds for a radial derivative multiplied by the vanishing factors.
Multiply by 1-s*t in the spin variable before taking absolute values.
"""
from source import *
def calc(M):
    c0,s0=param()
    G=load(M)
    p=len(G)
    L=np.full((p+1,p),a(0),object)
    for j in range(p):
        L[j,j]=a(1)
        if j:L[j-1,j]=-s0/2
        L[j+1,j]=-s0/2 if j else -s0
    d=1/(c0*(1-s0))
    def terms(i):
        l=max(0,i-1);r=min(p,i+2)
        return l,r,encode(L[i,l:r])
    P=[terms(i) for i in range(p+1)]
    v=np.array([a(0)]*3)
    start=perf_counter()
    for i,c in reversed(list(enumerate(M.panels))):
        z=np.zeros(3,float)
        V=G[:,c.sl]
        for l,r,A in P:
            Y=combine(A,np.ascontiguousarray(V[l:r]))
            T=jet(c,Y)
            T[7]=T[8] # auxiliary rows now give X^2 B and X^2 J
            Q=extras(c,Y,T)
            h=masses(Q[6:8]).sum(axis=(1,2))
            T[6]=T[8]
            H=masses(extras(c,Y,T)[9:10]).sum()
            z[:2]+=h
            z[2]+=H
        assert z.min()>1.e-105 and np.isfinite(z).all()
        q=af(z)*rd('1.00000001')*rd(factor)
        q[:2]*=d
        v=np.maximum(v,[t.upper() for t in q])
        print(i,*(x.str(7) for x in v),round(perf_counter()-start,2),flush=True)
    print('bounds',*(x.str(13) for x in v))
    return v
if __name__=='__main__':
    ctx.prec=480
    M,n=start()
    factor='1'
    calc(M)
