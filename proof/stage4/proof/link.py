"""End polynomial at b=5/8 for comparison after the next panel split."""
from contact import *
if __name__=='__main__':
    ctx.prec=492
    M,n=start()
    b=rd(5)/8;t=parameter(b)
    assert t==1 and bfun(t)==b
    g=getref(M,n,t)
    path=data/'H625.json'
    if sys.argv[1:]==['prepare']:
        assert not path.exists()
        L=Method(M.m,M.s,M.deg,Fr(5,8))
        assert L.edges==M.edges
        store(str(path),L,g,bits=212)
    A,h=restore(str(path))
    assert A.bf=='5/8'
    e=compare(M,g,A,h)
    print('b,t,a',b.str(18),t.str(18),(2*b.sqrt()/(1+b)).str(18),flush=True)
    print('third anchor',*(q.str(8) for q in e))
    assert all(q<rd('1e-30') for q in e)

