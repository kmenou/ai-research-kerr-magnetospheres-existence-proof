"""Instantiate the interval model on seven real variables."""
from pathlib import Path
s=Path('../geometry/jets.hpp').read_text()
s=s.replace('four variables','seven variables').replace('height squared (or height), and spin','spin, and four secant increments')
s=s.replace('v[4], q[10]','v[7], q[28]').replace('v{x,y,t,0}','v{x,y,t,0,0,0,0}')
s=s.replace('<4;','<7;').replace('<10;','<28;').replace('i=4;i<','i=7;i<')
s=s.replace('(abs(v[0])+abs(v[1]))+(abs(v[2])+abs(v[3]))','(abs(v[0])+abs(v[1]))+(abs(v[2])+abs(v[3]))+(abs(v[4])+abs(v[5])+abs(v[6]))')
i=s.index('inline double crossq')
j=s.index('inline L operator*(',i)
P=[(i,i) for i in range(7)]+[(i,j) for i in range(7) for j in range(i+1,7)]
I=','.join(str(i) for i,j in P);J=','.join(str(j) for i,j in P)
s=s[:i]+f"""static constexpr int firstQ[28]={{{I}}},secondQ[28]={{{J}}};
inline double crossq(const L&a,const L&b,int k){{
    if(k<7)return a.v[k]*b.v[k];
    int i=firstQ[k],j=secondQ[k];return a.v[i]*b.v[j]+a.v[j]*b.v[i];
}}
"""+s[j:]
Path('models.hpp').write_text(s)
s=Path('../geometry/box.hpp').read_text()
i=s.index('#ifdef SECOND');j=s.index('inline L tight(')
s=s[:i]+'#include "models.hpp"\n'+s[j:]
s=s.replace("mesh!=32","(mesh!=32&&mesh!=64)")
Path('realbox.hpp').write_text(s)

