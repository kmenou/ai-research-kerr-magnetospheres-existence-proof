"""Cross check interval DCT and jet code against independent Arb matrix products."""
from contact import getref,parameter
from source import *
import verify as old
def check(M,g,c,n,m):
    g0=g[c.sl]
    T=jet(c,encode(g0))
    v=coeffs(M,g,c)
    for j,w in enumerate(v):
        t=decode(T[j,:,:w.shape[1]])
        diff=abs(t-w)
        assert all(0 in q for q in diff.flat),(j,w.shape,diff.max())
    E=extras(c,encode(g0),T)
    P=parts(M,g,c)
    for i in range(10):
        if i<2:q=P[7+i]
        else:
            q=trow(P[4],c) if i==2 else v[5 if i==3 else (6 if i==9 else i-1)]
            for r in range(8 if i==9 else 16):q=old.vtimes(q)
            if i==2:q[:,:1]+=trow(P[0],c)
            if i==3:q[:,:1]+=v[2]
        d=decode(E[i,:,:q.shape[1]])-q
        assert all(0 in x for x in d.flat),i
    print('ten auxiliary rows enclose Arb results',flush=True)
    A=project(c,T,rd(M.bf),m,n)
    P=old.valnodes(1,M,c,v,n,m)
    D=old.transform(P)
    R=decode(A)*(a(4)/(m*n))
    R[0]/=2;R[:,0]/=2
    Q=R-D*rd(c.r)**2
    assert all(0 in z for z in Q.flat)
    print(c.n,'matched',n,m,'DCT coefficients, max difference',max(float(z.abs_upper()) for z in Q.flat),flush=True)
    V=endq(D.T).T*rd(c.r)**2
    w=norm(c,A)
    def test(k):
        for i,r in enumerate(abs(V).sum(axis=0)):
            assert rd(w[k,i])>=r,(k,i,w[k,i],r)
    for k in range(2):
        if not c.l:V=old.vtimes(V.T).T
        test(k)
    for r in range(3):
        for j in range(3):V=old.vtimes(V)
        X=V
        for j in range(4):
            test(4*r+j+2)
            V=np.pad(V,((0,0),(0,1)),constant_values=a(0))-old.vtimes(V)
        V=X
    print('14 mass rows enclose Arb results',flush=True)
if __name__=='__main__':
    ctx.prec=560
    M,n=start();g=getref(M,n,a(0));g=np.vectorize(lambda q:q.mid())(g)
    for i,n,m in [(0,704,38),(10,720,21),(28,768,56),(30,720,84),(32,720,88)]:check(M,g,M.panels[i],n,m)

