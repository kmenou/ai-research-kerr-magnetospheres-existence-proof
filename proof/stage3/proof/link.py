"""Use the previous grid at b=2/5 as a common trial in both calculations."""
from contact import *
if __name__=='__main__':
    ctx.prec=492
    M,n=start()
    A,h=restore('../data/H40.json')
    b=rd(A.bf);t=parameter(b)
    assert abs(t)<1 and 0 in b-bfun(t) and A.bf=='2/5'
    e=compare(M,getref(M,n,t),A,h)
    print('b,t,a',b.str(18),t.str(18),(2*b.sqrt()/(1+b)).str(18),flush=True)
    print('second anchor',*(q.str(8) for q in e))
    assert all(q<rd('1e-22') for q in e)
