"""Exact checks over the negative-root number field, including a cross-check
against the separate Q(sqrt(33)) construction for the extremal geometry."""
from flint import fmpq as Q,fmpq_poly as P
import series as c
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"checks"))
import bands

def verify(b,n):
    f,o,H=c.build(b,n)
    for z in [Q(0),Q(1,2),Q(1)]:c.invert(f,z)
    # Table-independent pole recurrence.
    C=f[3][-1]
    gamma=(c.L*c.g*c.g)[0]
    for m in range(1,n+1):
        assert C and f[2*m+1][1-2*m]==C
        C=(-C*gamma*(2*m-1)**2/((2*m+2)*(2*m+3)))%c.modulus
    print("b",b,"m(t)",c.modulus,"exact PDE through",2*n-1,
          "ends through",2*n,"both inverse identities through",2*n+1,flush=True)
    if b==1:
        F,O,_,J=bands.build(bands.g0,n)
        for left,right in [(f,F),(o,O),(H,J)]:
            for i,R in enumerate(right.x):
                terms={}
                for j in range(max(R.a.degree(),R.b.degree())+1):
                    # t = (3-sqrt(33))/12
                    p=P([R.a[j]+3*R.b[j],-12*R.b[j]])
                    if p:terms[j+R.h]=p
                assert left[i].a==terms
        print("All coefficients equal the independent extremal Laurent construction.")
if __name__=="__main__":
    for b,n in [(Q(1,10000),2),(Q(1,9),3),(Q(1,4),5),(Q(1,2),3),
                (Q(7,9),3),(Q(9999,10000),2),(Q(1),5)]:verify(b,n)

