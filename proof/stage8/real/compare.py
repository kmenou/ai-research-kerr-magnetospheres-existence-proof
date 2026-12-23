"""Run the interval comparison on A in 32 adjacent slabs."""
from pathlib import Path
import subprocess,os,sys,time
def run():
    dest=Path(os.getenv('OUTPUT','../../tmp8/cert/A'))
    assert dest.exists()
    env=os.environ|dict(OUTPUT=str(dest),DELT='.025',MULT='1.5',DEPTH='30',BOUND='.0001220703125',OMP_NUM_THREADS='1',OMP_STACKSIZE='32M')
    n=0
    for lo in list(map(int,sys.argv[1:])) or list(range(-1024,1024,64)):
        with (dest/f'real_{lo}_{lo+64}.log').open('w') as f:
            p=subprocess.run(['./positive',str(lo),str(lo+64)],env=env,stdout=f,stderr=subprocess.STDOUT)
            print(lo,p.returncode,int(time.monotonic()),flush=True)
            p.check_returncode()
        n+=1
    print('slabs checked',n)
if __name__=='__main__':run()
