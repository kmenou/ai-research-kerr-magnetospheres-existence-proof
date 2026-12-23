"""Real comparison on the complete closed spin interval."""
from jobs import *
def task(t):
    lo,hi=t
    j='1.5' if hi<=512 else '1.25'
    return cmd(f'real_{lo}_{hi}_{j}',['./positive',lo,hi],dir0.parent/'real',
               {'DELT':'.025','DELD':'-1','DELE':'-1','LOSS':'1',
                'DEPTH':'30','MULT':j,'BOUND':'0.0001220703125',
                'OMP_NUM_THREADS':'1','OMP_STACKSIZE':'32M'})
def tiles():
    return [(lo,lo+64) for lo in range(-1024,1024,64)]
def check():
    s=t=0;p=10000
    for lo,hi in tiles():
        j='1.5' if hi<=512 else '1.25'
        l=(dest/f'real_{lo}_{hi}_{j}.log').read_text().strip().split()
        assert len(l)==10 and l[::2]==['total','accepted','low','failed','time'] and l[7]=='0'
        a,b,c=int(l[1]),int(l[3]),float(l[5])
        assert a>=b>0 and c>0
        s+=a;t+=b;p=min(p,c)
    print('real comparison',len(tiles()),s,t,p)
if __name__=='__main__':
    if not __debug__:raise RuntimeError
    if sys.argv[1]=='check':check()
    else:
        L=tiles()
        L=sorted(L,key=lambda v:(abs(v[0]-512) if v[0]>=512 else abs(v[0]+1024)))
        if len(sys.argv)>2:L=[t for t in L if t[0] in set(map(int,sys.argv[2:]))]
        with ThreadPoolExecutor(int(sys.argv[1])) as exe:list(exe.map(task,L))
        if len(sys.argv)==2:check()

