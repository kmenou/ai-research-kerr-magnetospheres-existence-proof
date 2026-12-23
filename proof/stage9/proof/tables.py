"""Bounds for the rational radial parameter. See uniform geometry verifier."""
from enclose import *
retained=13
def check():
    X=modes()[1]
    geometry(X,retained)
    U=X.sum(axis=0).max(axis=0)
    print('direct envelopes',' '.join(x.str(6) for x in U))
    assert Fr(meta()['center'])*(1+Fr(meta()['scale']))/(1-Fr(meta()['scale']))<=Fr(1,64)
    assert max(U[:2])<rd('.00010')
    assert U[0]+U[23]<rd('.00045') and U[1]+U[24]<rd('.00045')
    assert max(U[4:6])<rd('.18')
    assert max(U[15:17])<rd('.36')
    assert max(U[26:28])<rd('.00055')
    assert max(U[28],U[31])<rd('.00070')
    # w_t=F+p*F_p, hence p^2*F_p the integral of p*w_{t,p}.
    assert U[29]+U[22]<rd('8')
    print('shape masses passed')
if __name__=='__main__':
    ctx.prec=350
    M,n=start()
    assert sys.argv[1]=='check'
    check()

