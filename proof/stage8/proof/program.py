from fractions import Fraction as Fr
import numpy as np
from physical import poly,make_loads
def tape():
    nodes={};cons={}
    Z=Fr(0)
    def node(t):
        if isinstance(t,N):return t
        v=Fr(t)
        if v not in cons:cons[v]=N(-len(cons)-1)
        return cons[v]
    def op(o,x,y):
        x=node(x);y=node(y)
        if o==2:
            if x==node(1):return y
            if y==node(1):return x
            if x==node(0) or y==node(0):return node(0)
        if o==0 and x==node(0):return y
        if o!=2 and y==node(0):return x
        if o!=1 and y.id<x.id:x,y=y,x
        k=(o,x.id,y.id)
        if k not in nodes:nodes[k]=N(15+len(nodes))
        return nodes[k]
    class N:
        def __init__(self,i):self.id=i
        def __add__(self,y):return op(0,self,y)
        __radd__=__add__
        def __sub__(self,y):return op(1,self,y)
        def __rsub__(self,y):return op(1,y,self)
        def __mul__(self,y):return op(2,self,y)
        __rmul__=__mul__
        def __truediv__(self,y):return self*Fr(1,y)
        def __neg__(self):return node(0)-self
        def __pow__(self,k):
            if k<=1:return self if k else node(1)
            return self*(self**(k-1))
    t=[N(i) for i in range(15)]
    den=make_loads(t[12],t[14],*t[:3],*t[9:12])[0]
    out=poly(*t[12:],*t[:12])
    def ident(i):
        if i<0:return 14-i
        if i<15:return i
        return i+len(cons)
    h=np.array([(o,ident(i),ident(j)) for o,i,j in nodes],dtype='i')
    return h,ident(out.id),ident(den.id),list(cons)
