"""Spin derivative margins for the physical luminosity calculation."""
from enclose import *
def check():
    T=modes()[1]
    n=len(T)
    if chart=='T':
        assert n==1 and Fr(meta()['scale'])==0
        K=[rd('1.001')]
        D=[rd('2.01')]
    else:
        assert Fr(1,2)<=Fr(meta()['scale'])<=Fr(7,10)
        K=[rd('1.04')**k for k in range(n)]
        D=[q*k*k for k,q in enumerate(K)]
    E=(T*np.array(K)[:,None,None]).sum(axis=0).max(axis=0)
    S=(T*np.array(D)[:,None,None]).sum(axis=0).max(axis=0)
    V=(T*np.array([a(k*k) for k in range(n)])[:,None,None]).sum(axis=0).max(axis=0) if chart!='T' else S
    print('complex',' '.join(t.str(6) for t in E))
    print('complex derivative',' '.join(t.str(6) for t in S))
    print('end derivatives',' '.join(t.str(6) for t in V[:4]))
    for i in (0,1):
        assert E[i]+E[i+23]<rd('.060')
        assert S[i]+S[i+23]<rd('.30')
        assert E[i+26]<rd('.065') and E[28+3*i]<rd('.095')
        assert E[i+4]<rd(3)
        assert V[i]<rd('.014') and V[i+2]<rd('.17')
    assert 0<dfun(1)<=rd('.207')
    if dfun(-1)<rd("1e-8"):assert max(E[:4])<rd(".00001")
    print('derivative masses passed')
if __name__=='__main__':
    ctx.prec=240
    M,n=start()
    check()
