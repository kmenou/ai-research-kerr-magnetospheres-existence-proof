"""Mass conditions at small spins. Build auxiliary tables only for chart A."""
from enclose import *
retained=13
def reserve():return [rd('2e-6')]*4+[rd('2e-5')]*5
def check():
    k=retained
    X=modes()[1]
    H=geometry(X,k)
    U=X.sum(axis=0).max(axis=0)
    print('direct envelopes',' '.join(x.str(6) for x in U))
    assert U[21]<rd('4')
    if chart=='A':
        assert U[21]<rd(".42")
        assert Fr(meta()['center'])==Fr(9,160) and Fr(meta()['scale'])==Fr(4,7)
        for row in H:assert all(x<t for x,t in zip(row,reserve()))
    else:
        assert dfun(1)<=rd('1/64') or Fr(meta()['center'])*(1+Fr(meta()['scale']))/(1-Fr(meta()['scale']))<=Fr(1,64)
        assert max(U[:2])<rd('.00010')
        assert U[0]+U[23]<rd('.00045') and U[1]+U[24]<rd('.00045')
        assert max(U[4:6])<rd('.18')
        assert max(U[15:17])<rd('.36')
        assert max(U[26:28])<rd('.00055')
        assert max(U[28],U[31])<rd('.00070')
    print('shape masses passed')
def build(M,j):
    assert chart=='A'
    v=decode(load(M,j,j+1)[0])
    affine_table(M,v,str(work/f'G{j}.tbl'),pan=18,fluct=[reserve()]*count() if j==0 else None)
if __name__=='__main__':
    ctx.prec=350
    M,n=start()
    if sys.argv[1]=='check':check()
    else:
        for j in list(map(int,sys.argv[2:])) or range(retained):
            t=perf_counter()
            build(M,j)
            print('wrote',j,round(perf_counter()-t,2),flush=True)

