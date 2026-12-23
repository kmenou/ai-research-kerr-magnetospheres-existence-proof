import scipy.linalg as la, numpy as np, os
from pathlib import Path
class Solver:
    def __init__(self,M,g,verbose=False,sample=None,hp=None):
        self.M=M
        m=M.m
        self.parts=[];F=[];self.rr=[]
        self.C=None;R=M.R
        if hp:
            from refine import mat,arr,a
            omit=int(os.getenv("OMIT",0));omit=omit if omit>=0 else int(.74*M.m)
            active=[k for k in range(m) if k!=omit]
            C=mat(arr(hp.R[0])[:,active]).inv().mid()
            self.C=C
            R=[R[0]]+[np.pad(np.array(arr(C*Z).T,float),((0,0),(1,0))) for Z in hp.R]
            R[1][active,1:]=np.eye(m-1)
            cols=arr(C).sum(axis=1)
            R.append(np.tile(np.r_[1.,np.array(cols,float)],(m,1)))
        path=os.getenv('LU','')
        if path:
            base=Path(path)
            base.mkdir(exist_ok=True)
        for i,c in enumerate(M.panels):
            if path and (base/f'data{i}.npz').exists():
                d=np.load(base/f'data{i}.npz')
                self.rr.append(d['ratios'])
                assert abs(M.al-d['av'])+abs(M.be-d['bv'])<1.e-10
                B=d['B'] if not c.last else None
                if not c.last:T=B[-m:]
                self.parts.append((d['r'],d['s'],(np.load(base/f'lu{i}.npy',mmap_mode='r'),d['piv']),B))
                continue
            print("building jacobian",i,flush=True)
            from method import evaluate,jacobian
            u=M.values(g,c) if sample is None else sample[i]
            p=c.y[:,None]**2
            f=evaluate(M.b,M.X,p,*u)
            Z=[B.copy() for B in c.A]
            if not c.last:
                for k in range(3):Z[k][:,-2]=float(k!=2)
            if hp:
                J,ratios=jacobian(M.b,M.X,p,u,R,Z,condense=True)
                self.rr.append(ratios)
            else:
                J=jacobian(M.b,M.X,p,u,R,Z)
            F.append(f)
            if not c.first:
                A=np.zeros((m,J.shape[1]))
                A[:,:m]=-T
                if not c.last:A[:,-2*m:-m]=-T
                A[:,m:2*m]=np.eye(m)
                J=np.vstack((A,J))
            if not c.last:
                J[:, -2*m:]=np.roll(J[:, -2*m:],m,axis=1)
            print("jacobian built",J.shape,flush=True)
            r=1/np.max(abs(J),axis=1)
            J*=r[:,None]
            n=J.shape[0]
            s=1/np.max(abs(J[:,:n]),axis=0)
            J[:,:n]*=s
            tmpfac=np.asfortranarray(J[:,:n])
            print("factoring",n,flush=True)
            fac=la.lu_factor(tmpfac,overwrite_a=True,check_finite=False)
            if not c.last:
                B=-la.lu_solve(fac,J[:,n:],check_finite=False)*s[:,None]
                T=B[-m:]
            else:B=None
            del J,tmpfac
            if path:
                import tri
                z=tri.compact(fac[0])
                np.save(base/f'lu{i}.npy',z,allow_pickle=False)
                del z
                np.savez(base/f'data{i}.npz',r=r,s=s,B=B if not c.last else np.array([0.]),ratios=ratios,av=M.al,bv=M.be,piv=fac[1])
                fac=(np.load(base/f'lu{i}.npy',mmap_mode='r'),fac[1])
            self.parts.append((r,s,fac,B))
            if verbose and not path:
                u=np.diag(fac[0])
                print(i,"pivots","%.1g"%np.min(abs(u)),"%.1g"%np.max(abs(u)),("T %.2g B %.2g first %.2g"%(np.max(abs(T)),np.max(abs(B)),np.max(abs(B[:,0])))) if not c.last else "-")
        self.res=np.vstack(F) if F else None
    def apply(self,b,prec=False):
        M=self.M;m=M.m
        out=[];k=0
        for i,(c,(r,s,fac,B)) in enumerate(zip(M.panels,self.parts)):
            x=b[k:k+c.n-1].copy()
            if len(self.rr):
                x[:,1:]-=self.rr[i]*x[:,:1]
            x=x.ravel()
            k+=c.n-1
            if i:x=np.r_[out[-1][-m:],x]
            out.append(s*la.lu_solve(fac,x*r,check_finite=False))
        ret=np.empty((M.n,m),object if prec else float)
        if prec:from refine import af
        for c,v,(_,_,_,B) in reversed(list(zip(M.panels,out,self.parts))):
            if not c.last:
                val=ret[c.sl.stop-2]
                x=(v+B@np.array(val,float))[:-m].reshape(-1,m)
                if prec:x=af(x)
                x[0]+=val
                x[2-int(c.first)]+=val
                ret[c.sl.start:c.sl.stop-2]=x
            else:ret[c.sl]=(af(v) if prec else v).reshape(-1,m)
        if self.C is not None:
            from refine import arr,mat
            ret[:,1:]=arr((mat(ret[:,1:])*self.C).mid())
        return ret

