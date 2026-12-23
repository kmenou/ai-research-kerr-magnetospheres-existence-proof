"""Partition the finite jobs among local cores. All jobs check their exit status."""
from pathlib import Path
import sys,subprocess,os
from concurrent.futures import ThreadPoolExecutor
import time
dir0=Path(__file__).resolve().parent
chart=os.getenv('CHART','A')
data=Path(os.environ.get('DATA','../data/'+chart)).resolve()
dest=Path(os.environ.get('OUTPUT','../../tmp9/cert/'+chart)).resolve()
os.environ['DATA']=str(data)
from tables import retained
from source import count
dest.mkdir(exist_ok=True,parents=True)
def cmd(name,args,base=dir0,env={}):
    t=time.monotonic()
    with open(dest/(name+'.log'),'w') as f:
        p=subprocess.run([str(x) for x in args],cwd=base,stderr=subprocess.STDOUT,stdout=f,env=os.environ|{'OUTPUT':str(dest),'OPENBLAS_NUM_THREADS':'1'}|env)
    print(name,'elapsed %.1f status %d'%(time.monotonic()-t,p.returncode),flush=True)
    if p.returncode:
        print('last lines',*(dest/(name+'.log')).read_text().splitlines()[-8:],sep='\n',flush=True)
        p.check_returncode()
    return p.returncode
def pythonjob(i,script,args):
    return cmd(i,[sys.executable,'-u',script+'.py',*args])
def split(x,p):
    # Distribute costs that increase with panel number.
    for i in range(p):
        v=[z for j,z in enumerate(x) if j%(2*p) in (i,2*p-1-i)]
        if v:yield i,v
def task(N,ids,j):
    return pythonjob(f'nodes{N}_{ids[0]}','continuum',['run',N,*ids])
def rungeo(q):
    m,lo,hi=q
    return cmd(f'geo{m}_{lo}_{hi}',['./check',str(dest/'G'),retained,lo,hi,m],dir0.parent/'geometry',{'OMP_NUM_THREADS':'1','OMP_STACKSIZE':'32M','DEPTH':'25'})
def geos(w):
    # Endpoints in units of 1/1024
    L=range(-1024,1024,w)
    assert 2048%w==0
    return [(m,x,x+w) for m in [0,2,1,-1] for x in L]
if __name__=='__main__':
    t=time.monotonic()
    action=sys.argv[1]
    nmax=int(sys.argv[2])
    with ThreadPoolExecutor(nmax) as pool:
        if action=='mass':
            futures=[pool.submit(pythonjob,'mass'+str(i),'enclose',['calc',*ids]) for i,ids in split(list(range(count()-1,-1,-1)),nmax)]
            for f in futures:f.result()
            pythonjob('tables','tables',['check'])
            if chart!='T':pythonjob('survey','continuum',['survey'])
        elif action=='tables':
            futures=[pool.submit(pythonjob,'table'+str(i),'tables',['build',*ids]) for i,ids in split(list(range(retained)),nmax)]
            for f in futures:f.result()
        elif action=='geos':
            w=int(sys.argv[3])
            for x in pool.map(rungeo,geos(w)):assert x==0
        elif action=='nodes':
            N=int(sys.argv[3])
            skip=set(map(int,sys.argv[4:]))
            X=[i for i in range(N) if i not in skip]
            futures=[pool.submit(task,N,ids,i) for i,ids in split(X,nmax)]
            for f in futures:f.result()
        elif action=='sample':
            N=int(sys.argv[3])
            X=list(map(int,sys.argv[4:]))
            futures=[pool.submit(task,N,ids,i) for i,ids in split(X,nmax)]
            for f in futures:f.result()
        elif action=='events':
            pythonjob('events','critical',[])
        else:raise ValueError(action)
    print(action,'completed in %.1f s'%(time.monotonic()-t),flush=True)

