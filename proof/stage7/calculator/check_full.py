"""Compare the compact tables to the uncompressed 320-bit checker.
From each stage's proof folder run python ../../stage7/calculator/check_full.py
after compiling kernel.so. No compiled code is used by kerr.py.
"""
import sys
from pathlib import Path
sys.path.insert(0,str(Path.cwd()))
from source import *
import kerr
import hashlib
from fractions import Fraction as F

if not __debug__:raise RuntimeError('assertions required')
ctx.prec=500
M,n=start()
stage=int(Path.cwd().parent.name[5:])
give=load(M)
for t in [rd(-1),rd(0),rd(17)/32,rd(1)]:
    fraction=F(str(bfun(t).mid().str(105,radius=False)))
    if t==-1 or t==1:
        fraction=kerr.SETTINGS[stage][int(t==1)]
    s=kerr.Solution(b=fraction,stage=stage)
    assert abs(t-s.varpi)<rd('1e-95')
    C=combine(encode([s.varpi.chebyshev_t(j) for j in range(n)]),give)
    count=0
    for j,c in enumerate(M.panels):
        # Standard angular basis from the checker's linear end constraints
        # vs independently quantized integer moments
        m=mul(angP(c),decode(C[c.sl]))
        tab=s.weights(j)*a(2)**(-224)
        err0=max(w.abs_upper() for w in (m-tab).flat)
        assert err0<rd('1e-27'),(j,err0)
        count+=m.size
    print(stage,'parameter',t.str(7),'all',count,'coefficients checked',flush=True)

