#pragma once
#include "box.hpp"
inline void require(bool ok,int n){if(!ok)throw More{n};}
inline bool between(L a,double l,double r){return a.lo()>l&&a.hi()<r;}
inline bool box(C z,double l,double r,double i){return between(z.a,l,r)&&(z.d*vt).mag()<i;}
inline bool smaller(C z,double r){return z.mag()<r;}
inline bool bigger(C z,double r){return norm(z).lo()>r*r*(1+eps);}
struct Geo {
    const Data& data;
    L b;
    // mode 0 entire straight strip, 1 deformed contours, 2 real roots
    int mode=0;
    bool debug=false;
    void test(L a,L Y,L t2,int panel,L j0,int ratio=-1,L arg=0)const{
        v2=t2;
        if(!mode)v2=sq(L(.09375));
        if(mode==2)v2=0;
        vt=mode==2?L(1):root(v2);
        L d=root(b),e=(1-b)/(1+b),ah=2*d/(1+b),rp=1+e,hb=(1+b)/2;
        L ymax=ldexp(1.,1-data.pan+panel);
        L y=panel==0?ymax*(Y+1)/2:ymax*(Y+3)/4;
        L p=y*y;
        L x=sq(sq(sq(a))),x2=x*x;
        L sh=e*(1-x2)*.5,ch=e*(1+x2)*.5;
        L ec=e;
        L shc=ec*(1-x2)*.5,chc=ec*(1+x2)*.5;
        L j=j0*j0,den=sq(shc)+j*x2;
        L H=(sq(shc)-j*x2)/den,Hp=4*shc*chc*j*x2/sq(den);
        L kg0=sq(L(j0.c<1.75?1.03125:1.875)),wg=j0.c<1.75?4.75:5;
        L dg=sq(shc)+kg0*x2,hg=(sq(shc)-kg0*x2)/dg;
        L g=wg*sq(shc)*kg0*x2/sq(dg);
        C em=mode==2?C(1):expm(!mode?t2:H);
        C rc=x+(em+x2*conj(em))*e*.5;
        C rs=(em-x2*conj(em))*e*.5;
        C Rc=sq(rc)+x2*sq(ah);
        C af=rs/Rc,al=x*af;
        L af2=norm(af),A2=x2*af2;
        C zf=2*rp/Rc,z=x2*zf,beta=b*z/(1+b);
        C X=rp*x/rc,v=a*root(root(root(rp/rc)));
        State st=data.state(panel,v,Y);
        L Fj[2]={1+st.u,1+st.i},wj[2]={1+st.w,1+st.j},Sj[2],qj[2];
        for(int i:{0,1}){
            Sj[i]=Fj[i]*(2-p*Fj[i]);
            qj[i]=wj[i]*(1/Sj[i]-(i?b/(1+b):L(0))*p);
        }
        L Q=qj[0]+qj[1],ll=1/(2*Q),om=ll*qj[0];
        L oj[2]={ll*qj[1]/Q,-ll*qj[0]/Q};
        C F=Fj[0]+sq(X)*st.V,w=wj[0]+sq(X)*st.W;
        C t=p*F,u=1-t,S=F*(2-t),s=p*S,h=1-beta*s,G=S/sq(h);
        C q=w*(1/S-beta*p);
        C Ca=-h*X*(1+b*sq(X))*st.B/(S*hb);
        C C0=Ca*al,rel=1+p*G*sq(C0);
        C mu=z*.5-om,c=1-ah*d*s*om,normm=mu-(ah/d)*sq(al)*c;
        C ax=sq(c)/S;
        if(!mode){
            require(smaller(mu,.318)&&z.mag()+(1-z).mag()<1.13999999999,29);
            if(x.lo()<.0361)require(zf.mag()<(1-eps)*4.8*af2.lo(),28);

            require(box(F,.55,1.03,.025)&&box(w,.55,1.42,.029),30);
            require(box(q,.492,1.08,.014)&&box(h,.68,1.015,.024),31);
            require(box(S,.97,2.04,.050)&&box(G,.97,2.37,.095),32);
            require(smaller(C0,.10)&&smaller(Ca,.71),33);
            require(smaller(beta,.315)&&smaller(z,1.06)&&smaller(al,.219),34);
            require(smaller(b*x*zf*rc/(1+b),.45),35);
            require(box(G*q*q/rel,.266,1.98,.065),36);
            require(smaller(y*G*q*C0/rel,.07),37);
            require(between(qj[0],.495,1.062)&&between(qj[1],.495,1.063),38);
            require(between(om,.246,.268)&&between(ll,.245,.505),39);
            require(between(sq(ll)/qj[0],.060,.51),40);
            require(between(16*sq(ll)/(qj[0]*sq(2-p)*(2-p)),.80,1.30),46);
            L D=(Sj[1]*wj[0]*(1+b)+Sj[0]*wj[1]*(1+b*sq(1-p*Fj[1])))/4;
            require(D.lo()>.49,41);
            L d2=sq(om)*Sj[0]/qj[0];
            require(between(d2,.055,.29),55);
            require((sq(qj[0])*Sj[0]).lo()>.4,56);
            require(between(16*sq(om)/sq(wj[0]),.985,1.14),57);
            require(smaller(C(1)-w,.47),42);
            C sig=1+b*sq(X)*sq(u);
            require(bigger(sig,.965),43);
            C ratio=b*sq(1+b*sq(X))/(sq(hb)*(1-b*X)*sq(w*sig*D)*(w*sig*D));
            require(smaller(ratio/b,40.),45);
            if(x.lo()<.0361){
                C cf=sq(rp/rc)/af2;
                C dq=cf*st.W*(1/S-beta*p)-wj[0]*(cf*st.V*(2-p*(F+Fj[0]))/(S*Sj[0])+p*b*zf/((1+b)*af2));
                C Ca2=-h*(rp/rc)*(1+b*sq(X))*st.B/(S*hb*af);
                require(smaller(Ca2,13)&&smaller(dq,5.5),44);
            }
            return;
        }
        if(mode==2){
            require((16*sq(om)*Sj[0]/(qj[0]*sq(2-p))).hi()<1.30,47);
            L ac=ah*d*om*p*Sj[0],ivw=1/sq(wj[0]);
            {
                L mag=ax.a*rel.a-b*sq(p)*G.a*sq(mu.a)*sq(Ca.a);
                if(x.c<.6){
                    L cf=sq(rp/rc.a)/af2;
                    L dq=cf*st.W.a*(1/S.a-beta.a*p)-wj[0]*
                         (cf*st.V.a*(2-p*(F.a+Fj[0]))/(S.a*Sj[0])+p*b*zf.a/((1+b)*af2));
                    mag=mag+b*p*sq(ll)*(dq+zf.a*Q/af2)*(q.a+qj[0]-z.a*Q);
                }else{
                    L S8=0,S16=0;
                    for(int i=0;i<16;i++){
                        S16=S16*v.a+1;if(i==7)S8=S16;
                    }
                    L Fh=(sq(X.a)*st.Vh.a-S16*(st.i-st.u));
                    L wh=(sq(X.a)*st.Wh.a-S16*(st.j-st.w));
                    L bh=-b*S16/((1+b)*(1+b*sq(X.a)));
                    L qh=wh*(1/S.a-beta.a*p)-wj[1]*(Fh*(2-p*(F.a+Fj[1]))/(S.a*Sj[1])+bh*p);
                    L invh=sq(1+b*sq(X.a))/(sq(hb)*sq(X.a)*(1-b*X.a)*S8);
                    L delA=(rc.a+rp*x)*Rc.a/(x2*(rc.a-(1-e)*x));
                    L ap=qh*invh+delA*Q;
                    mag=mag+b*p*sq(ll)*ap*(q.a+z.a*Q-qj[0]);
                }
                require(mag.lo()>.30,48);
            }
            C k=sq(al)*ax-b*p*sq(mu);
            L g2=A2+b*p/16;
            if(k.a.lo()>.00010001*g2.hi()||k.a.hi()<-.00010001*g2.hi())return;
            int near=x.c>.24;
            require((near?mu.a.lo()> .12:mu.a.hi()<-.12),50);
            L uu=(ax.a+iv(-.00011,.00011))/(sq(mu.a)+ax.a/16);
            L co=normm.a*rel.a/sq(q.a);
            L prin=uu*(sq(ll)/Q-co*oj[near]),oth=uu*(sq(ll)/Q-co*oj[1-near]);
            require((prin-iv(0,oth.mag())).lo()>.40,51);
            require(uu.hi()<16.1&&uu.lo()>2,52);
            return;
        }
        L ga,Z,U;
        if(ratio>=0){
            L vv=1/root(1+sq(arg));
            Z=ratio==0?vv:arg*vv;U=4*(ratio==0?arg*vv:vv);
            ga=iv(0,(1+eps)*sqrt((A2+b*p/16).hi()));
        }else{
            ga=root(A2+b*p/16);Z=x*root(af2)/ga;U=d*y/ga;
        }
        L W=root(norm(em+x2*conj(em))/norm(em-x2*conj(em)));
        C K=sq(Z)*sq(af)*ax/af2-sq(U)*sq(mu),qq=K*rel/(q*q*q);
        if(x.hi()>.035){
            require((q-(1-z)*qj[0]-z*qj[1]).mag()<Z.lo(),68);
        }
        L normB=0;
        for(int i=0;i<2;i++)normB=normB+16*(sq(ll)/Q-normm*rel*oj[i]/sq(q)).mag();
        if(x.hi()<.035){
            C A0=sq(af)*ax/af2*rel/(q*q*q),A1=16*sq(mu)*rel/(q*q*q);
            L cr=sq((A0*conj(A1)).d);
            require(cr.lo()>(1+eps)*.22*norm(A0+A1).hi(),60);
            require((sq(normB)*norm(A0)).hi()<(1-eps)*1.25*cr.lo(),61);
        }else{
            require(norm(qq).lo()>(1+eps)*.22*v2.hi(),60);
            require(sq(normB*sq(U)/16).hi()*v2.hi()<(1-eps)*1.25*norm(qq).lo(),61);
        }
        require(W.lo()>.93&&W.hi()<26,62);
        L gp0=(wg/2)*hg*4*shc*chc*kg0*x/sq(dg)/root(af2)*ga*y;
        require(gp0.mag()<3.5,63);
        L c0=wg*sq(shc)*kg0*x/sq(dg)/root(af2)*ga*U/16;
        require(c0.mag()*(z.mag()+(1-z).mag())<.365,64);
        L xr=x+ch, Rr=sq(xr)+sq(ah)*x2;
        L zr=2*rp*x2/Rr;
        L del=sq(sh)*(xr+rp*x)/(Rr*(xr-(1-e)*x));
        L T0=.005*del+.065*(A2+b*p/16);
        L co=sq(c0)*(sq(1-z.a)/T0+200*x2*sq(zf.a)*Rr/(2*rp));
        require(co.hi()<6.24,67);
        require(Hp.mag()<1.5,65);
        require(between(ga*root(af2),-.001,2),66);
    }
};

