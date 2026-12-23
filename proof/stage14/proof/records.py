"""Check coverage of the geometry and comparison transcripts."""
from jobs import *
def geometry(w=64):
    counts={}
    for m,l,r in geos(w):
        row=(dest/f'geo{m}_{l}_{r}.log').read_text().strip().split()
        assert row[:9]==['spin',str(l),str(r),'mode',str(m),'panels','0','20','total']
        assert row[10:13:2]==['leaves','lower'] and row[-2:]==['failed','0']
        a,b,p=int(row[9]),int(row[11]),float(row[13])
        assert a>=b>0 and p>0
        c=counts.setdefault(m,[0,0,0,1000])
        c[0]+=1;c[1]+=a;c[2]+=b;c[3]=min(c[3],p)
    for m,value in counts.items():print('geometry',m,*value)
if __name__=='__main__':
    if not __debug__:raise RuntimeError
    geometry()

