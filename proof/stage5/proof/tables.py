"""Small, independently rounded tables for the four-variable geometry check."""
from enclose import *
retained=12
def reserve():return [rd('2e-9')]*4+[rd('3e-7')]*5
def check():
    k=retained
    X=modes()[1]
    H=geometry(X,k)
    displacement(X)
    for row in H:assert all(x<t for x,t in zip(row,reserve()))
    assert X.sum(axis=0)[:,21].max()*rd('.788')<rd('10.0')
def build(M,j):
    v=decode(load(M,j,j+1)[0])
    affine_table(M,v,str(work/f'G{j}.tbl'),pan=19,fluct=[reserve()]*32 if j==0 else None)
if __name__=='__main__':
    ctx.prec=350
    M,n=start()
    if sys.argv[1]=='check':check()
    else:
        for j in list(map(int,sys.argv[2:])) or range(retained):
            t=perf_counter()
            build(M,j)
            print('wrote',j,round(perf_counter()-t,2),flush=True)

