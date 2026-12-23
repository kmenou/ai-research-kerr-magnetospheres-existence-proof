#pragma once
#include "box.hpp"
struct Params{
    const Data& data;
    L b;
    double floor=.04,diag=.002, extra=.035;
    bool debug=false;
    // x = exp(-xi) = a^8.  zeta = xi + i tau H.
    array<array<C,5>,5> form(L a,L Y,L t2,int panel,L j0,int ratio=-1,L arg=0)const{
        v2=t2; vt=root(v2);
        L d=root(b),e=(1-b)/(1+b),ah=2*d/(1+b),rp=1+e,hb=(1+b)/2;
        L ymax=ldexp(1.,-17+panel);
        L y=panel<17?(panel==0?ymax*(Y+1)/2:ymax*(Y+3)/4):
           data.pan==20?(panel==19?(30+2*Y)/32:panel==18?(25+3*Y)/32:(19+3*Y)/32):
              (panel==18?(29+3*Y)/32:(21+5*Y)/32);
        L p=y*y;
        L a8=data.s==16?sq(a):a;
        L x=sq(sq(sq(a8))),x2=x*x;
        L sh=e*(1-x2)*.5,ch=e*(1+x2)*.5;
        L ec=e;
        L shc=ec*(1-x2)*.5,chc=ec*(1+x2)*.5;
        L j=j0*j0,den=sq(shc)+j*x2;
        L H=(sq(shc)-j*x2)/den,Hp=4*shc*chc*j*x2/sq(den);
        L g=5*sq(shc)*j*x2/sq(den),gp=-2.5*H*Hp;
        C em=expm(H),eg=expm(-2*g),eg1=C(0,-2)*expm(-2*g,true);
        C jac(1,Hp);
        C rc=x+(em+x2*conj(em))*e*.5;
        C rs=(em-x2*conj(em))*e*.5;
        C Rc=sq(rc)+x2*sq(ah);
        C af=rs/Rc;
        L af2=norm(af);
        L ab=root(af2);
        C f=af/ab,fc=conj(f);
        C zf=2*rp/Rc,z=x2*zf,beta=b*z/(1+b);
        L W=root(norm(em+x2*conj(em))/norm(em-x2*conj(em)));
        L gh=5*sq(shc)*j/(sq(den)*af2);
        C hh=gh*eg1; // (eg-1)/|alpha|^2
        L rr=x+ch,RR=sq(rr)+x2*sq(ah);
        L zr=2*rp*x2/RR, ar=sh/RR; // real z and alpha/x
        L wr=ch/RR-2*rr*sq(ar);
        // Real alpha' = x wr; real z' = -2*rr*ar*zr.
        bool first=j0.c<1;
        L dz=-2*rr*sq(ar)*zr;
        auto ft=[&](L B,array<double,18> par){
            L den=1+B*p,r=p/den;
            L c=0,dc=0;
            for(int i=8;i>=0;i--){
                dc=dc*zr+c;
                c=c*zr+op(par[i])+r*op(par[i+9]);
            }
            return (wr*c+dz*dc)/den;
        };
        L pr[2];
        if(first){
           pr[0]=ft(op(2.3),{5.741,4.484,13.931,-12.249,16,16,-16,-0.017,16,-16,-16,-16,-16,-6.499,-16,-16,-16,-7.231});
           pr[1]=-ft(4.,{1.316,2.833,-9.508,15.417,-16,-16,16,16,-11.726,-1.97,5.021,16,16,-16,-16,16,16,16});
        }else{
           pr[0]=ft(op(2.3),{5.776,6.765,6.732,-4.802,16,3.748,-16,8.338,16,-16,-16,-16,-16,7.005,-16,-16,-16,-16});
           pr[1]=-ft(4.,{0.902,2.215,-11.272,16,-16,-16,16,16,-14.684,0.936,3.688,16,16,-16,8.501,16,16,16});
        }
        C X=rp*x/rc,g8=root(root(root(rp/rc))),v=a8*g8;
        C u16=data.s==16?a*root(g8/(3-2*v)):v;
        State st=data.state(panel,u16,Y);
        bool inner=x.c>.8*e.c;
        int n=inner?1:0,l=1-n;
        L sig=inner?1:-1;
        L Fj[2]={1+b*st.u,1+b*st.i},wj[2]={1+b*st.w,1+b*st.j},Sj[2],qj[2];
        for(int i:{0,1}){
            Sj[i]=Fj[i]*(2-p*Fj[i]);
            qj[i]=wj[i]*(1/Sj[i]-(i?b/(1+b):L(0))*p);
        }
        L Q=qj[0]+qj[1],ll=1/(2*Q),om=ll*qj[0];
        L oj[2]={ll*qj[1]/Q,-ll*qj[0]/Q};
        L ln=sq(ll)/qj[n],lf=sq(ll)/qj[l];
        C wbar,wa,df,dw;
        // wbar is the far end coefficient. wa = wbar/|alpha|^2.
        if(inner){
            wa=sq(f)*(rc+rp*x)*Rc/(x2*(rc-(1-e)*x));
            wbar=1-z;
            C v8=(1+v)*(1+sq(v))*(1+sq(sq(v)));
            if(data.s==16)v8=v8*(1+u16)/(1+2*sq(u16));
            C cf;
            // (1-X)/alpha^2 = R^2/[r(r-r_-)].
            cf=b*sq(f)*sq(Rc)/(x2*rc*(rc-(1-e)*x));
            df=cf*(-(1+X)*st.V+st.Vh/v8);dw=cf*(-(1+X)*st.W+st.Wh/v8);
        }else{
            wbar=z;wa=zf/af2;
            C cf=b*sq(rp/rc)/af2;
            df=cf*st.V;dw=cf*st.W;
        }
        C F=Fj[0]+b*sq(X)*st.V,w=wj[0]+b*sq(X)*st.W;
        C t=p*F,u=1-t,S=F*(2-t),s=p*S,h=1-beta*s,G=S/sq(h);
        C q=w*(1/S-beta*p);
        C dq=dw*(1/S-beta*p)-wj[n]*(df*(2-p*(F+Fj[n]))/(S*Sj[n])-sig*p*b*wa/(1+b));
        // dq=(q-qj[n])/|alpha|^2, beta-beta_j = -sig*b*wbar/(1+b).
        C Nk=-y*h*b*X*(1+b*sq(X))*st.B*f/(S*hb); // y*C/|alpha|
        C Nd=-2*y*rc*b*x*zf*f*s/((1+b)*h);
        C j1=2*u/h,j2=-2*s/sq(h)+4*beta*s*sq(u)/(sq(h)*h);
        C Nd2=Nd*j1/h;
        C l1=j1*(2/h-1),l2=j2*(2/h-1)+2*sq(j1)*beta*s/sq(h);
        L g2=x2*af2+b*p/16;
        L ga,Z,U;
        if(ratio>=0){
            // A pointer to a subinterval of 0<=arg<=1. Z/U or U/Z is bounded.
            L vv=1/root(1+sq(arg));
            Z=ratio==0?vv:arg*vv;U=4*(ratio==0?arg*vv:vv);
            ga=iv(0,(1+eps)*sqrt(g2.hi()));
        }else{
            ga=root(g2); Z=x*ab/ga; U=d*y/ga;
        }
        L zz=sq(Z),uu=sq(U);
        C mu=z*.5-om,omc=1-ah*d*s*om,normm=mu-(ah/d)*x2*sq(af)*omc;
        C ax=sq(f)*sq(omc)/S;
        C ad=-sq(f)*omc*(2-omc)*j1/S;
        C add=sq(f)*((1+sq(1-omc))*sq(j1)-omc*(2-omc)*j2)/S;
        C F0=zz*ax-uu*sq(mu),M=F0*G,Md=(zz*ad+l1*F0)*G;
        C Mdd=(zz*add+2*l1*zz*ad+(sq(l1)+l2)*F0)*G;
        C jd=ad+g2*(Md*sq(Nk)+2*M*Nk*Nd);
        C jdd=add+g2*(Mdd*sq(Nk)+4*Md*Nk*Nd+2*M*(Nk*Nd2+sq(Nd)));
        C rel=1+x2*af2*G*sq(Nk);
        C q2=sq(q),q3=q*q2;
        C A[3][3],B[3][2],P[3][2],E[2][2];
        A[0][0]=fc*jdd/(2*q);
        A[0][1]=A[1][0]=-fc*Z*jd/(2*q2);
        A[0][2]=A[2][0]=fc*ga*(Md*Nk+M*Nd)/q;
        A[1][1]=fc*F0*rel/q3;
        A[1][2]=A[2][1]=-fc*Z*ga*M*Nk/q2;
        A[2][2]=fc*M/q;
        // B is the mixed block after the R_E shift. P = (eg-1)/(i tau) A e_q U/(16 Z) r.
        L qn=qj[n],mu0=ll*qn;
        C amm=wa*(-mu0+wbar/4)*rel/q3+sq(mu0)*(G*sq(Nk)/q3-dq*(q2+q*qn+sq(qn))/(q3*sq(qn)*qn));
        C aa=ax*rel/q3-uu*g2*amm;
        C bb0=-( (-sig*wa/2-(ah/d)*sq(f)*omc)*rel/q2+
                    sig*mu0*(G*sq(Nk)/q2-dq*(q+qn)/(q2*sq(qn))) );
        C bb[2]={oj[0]*bb0,oj[1]*bb0};
        L rf=zz*wa.a,kf=-wa.a*uu/16,rn=1-wbar.a,kn=1-g2*kf;
        C kn0=ln*kn+g2*bb[n]+aa*rn/16,kl0=ln*kf+bb[l]+aa*rf/16;
        C nd=(ah/d)*sq(f)*(1-omc)*j1*rel+normm*G*(l1*sq(Nk)+2*Nk*Nd);
        // Far E scaled by 1/gamma, close E unchanged.
        C eh=gh*(-2)*expm(-2*g,true); // (eg-1)/(i tau |alpha|^2)
        for(int k:{0,1}){
            L rw=k==n?rn:ga*rf;
            L kg=k==n?ga:L(1);
            B[0][k]=fc*U*(ga*kg*nd*oj[k]/q-jd*rw/(32*q2));
            B[1][k]=fc*Z*U*(k==n?kn0:ga*kl0);
            B[2][k]=fc*U*(2*kg*normm*G*Nk*oj[k]/q-ga*M*Nk*rw/(16*q2));
            for(int a0=0;a0<3;a0++)P[a0][k]=g2*Z*eh*A[a0][1]*U*rw/16;
        }
        L rf0=rf*uu/16,rn0=rn*uu/16;
        E[n][n]=fc*(eg*rn0*kn0+rn0*g2*bb[n]-kn*ln+g2*wa*ln);
        E[n][l]=fc*ga*rn0*(eg*kl0+bb[l]);
        E[l][n]=fc*ga*(eg*rf0*kn0+g2*rf0*bb[n]-kf*ln);
        E[l][l]=fc*(eg*g2*rf0*kl0+g2*rf0*bb[l]-wa*lf);
        array<array<C,5>,5> Qm;
        C k2=5*H*(4*shc*chc*j*x/sq(den))*(ga*y/ab)*eg;
        C left[3]={jac*eg,jac*eg,conj(jac)*eg};
        // Store Q_ij in real-part, imaginary-part/tau form.
        for(int i=0;i<3;i++)for(int k=i;k<3;k++){
            C part=(left[i]+left[k])*A[i][k];
            C dif;
            if(i<k&&k==2)dif=2*Hp*eg*A[i][k];
            if(i==0){part=part+C(0,1)*k2*A[2][k];dif=dif+k2*A[2][k];}
            if(k==0){part=part+C(0,1)*k2*A[2][i];dif=dif-k2*A[2][i];}
            Qm[i][k]=C(-part.d,-dif.d)/(4*W);
        }
        for(int i=0;i<3;i++)for(int k:{0,1}){
            C part=(left[i]+jac)*B[i][k]+C(0,1)*jac*P[i][k];
            C dif=(jac*gh*x2*af2*(-2)*expm(-2*g,true)-
                     (i==2?2*Hp*eg:C(0)))*B[i][k]-jac*P[i][k];
            if(i==0){part=part+C(0,1)*k2*B[2][k];dif=dif+k2*B[2][k];}
            Qm[i][3+k]=C(-part.d,-dif.d)/(4*W);
        }
        for(int i=0;i<2;i++)for(int k=i;k<2;k++){
            Qm[3+i][3+k]=C(-(jac*(E[i][k]+E[k][i])).d/(4*W));
        }
        for(int i=0;i<2;i++){
            L rrw=i==n?g2:L(1);
            L val=i==n?(i==0?1-zr:zr):
              (n==0?zz*(2*rp/RR)/af2:L(0));
            // In the inner-anchor case delta_R/gamma^2 = Z^2 delta_R/|alpha|^2.
            if(n==1&&i==0)val=zz*(1-zr)/(x2*af2);
            Qm[3+i][3+i]=Qm[3+i][3+i]+rrw*(pr[i]/(W*ab)-op(extra))-op(diag)*val;
        }
        for(int i=0;i<3;i++)Qm[i][i]=Qm[i][i]-op(floor);
        if(debug){
            cerr<<"f "<<f<<" ga "<<ga<<" Z "<<Z<<" U "<<U<<" v "<<v<<" V "<<st.V<<" B "<<st.B<<" N "<<Nk<<" q "<<q<<" dq "<<dq<<" qj "<<qj[0]<<" "<<qj[1]<<endl;
            cerr<<"aa "<<aa<<" bb "<<bb[0]<<" "<<bb[1]<<" gamma "<<ga<<" K "<<F0<<endl;
        }
        return Qm;
    }
};

