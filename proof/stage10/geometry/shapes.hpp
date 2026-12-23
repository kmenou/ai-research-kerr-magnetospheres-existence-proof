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
        C em=mode==2?C(1):expm(!mode?t2:H);
        C rc=x+(em+x2*conj(em))*e*.5;
        C rs=(em-x2*conj(em))*e*.5;
        C Rc=sq(rc)+x2*sq(ah);
        C af=rs/Rc,al=x*af;
        L af2=norm(af),A2=x2*af2;
        C zf=2*rp/Rc,z=x2*zf,beta=b*z/(1+b);
        C X=rp*x/rc,g8=root(root(root(rp/rc))),v=a8*g8;
        C u16=data.s==16?a*root(g8/(3-2*v)):v;
        State st=data.state(panel,u16,Y);
        L Fj[2]={1+b*st.u,1+b*st.i},wj[2]={1+b*st.w,1+b*st.j},Sj[2],qj[2];
        for(int i:{0,1}){
            Sj[i]=Fj[i]*(2-p*Fj[i]);
            qj[i]=wj[i]*(1/Sj[i]-(i?b/(1+b):L(0))*p);
        }
        L Q=qj[0]+qj[1],ll=1/(2*Q),om=ll*qj[0];
        L oj[2]={ll*qj[1]/Q,-ll*qj[0]/Q};
        C F=Fj[0]+b*sq(X)*st.V,w=wj[0]+b*sq(X)*st.W;
        C t=p*F,u=1-t,S=F*(2-t),s=p*S,h=1-beta*s,G=S/sq(h);
        C q=w*(1/S-beta*p);
        C Ca=-h*b*X*(1+b*sq(X))*st.B/(S*hb);
        C C0=Ca*al,rel=1+p*G*sq(C0);
        C mu=z*.5-om,c=1-ah*d*s*om,normm=mu-(ah/d)*sq(al)*c;
        C ax=sq(c)/S;
        if(!mode){
            require(smaller(mu,.29)&&z.mag()+(1-z).mag()<1.13999999999,29);
            if(x.lo()<.0161)require(zf.mag()<(1-eps)*7.5*af2.lo(),28);

            require(box(F,.210,1.03,.025)&&box(w,.210,2.24,.046),30);
            require(box(q,.492,1.20,.014)&&box(h,.522,1.015,.024),31);
            require(box(S,.420,2.04,.050)&&box(G,.420,3.75,.135),32);
            require(smaller(C0,.191)&&smaller(Ca,4.5),33);
            require(smaller(beta,.476)&&smaller(z,1.06)&&smaller(al,.219),34);
            require(smaller(b*x*zf*rc/(1+b),.505),35);
            require(box(G*q*q/rel,.100,5.1,.16),36);
            require(smaller(y*G*q*C0/rel,.105),37);
            require(between(qj[0],.495,1.09)&&between(qj[1],.495,1.20),38);
            require(between(om,.230,.266)&&between(ll,.218,.505),39);
            require(between(sq(ll)/qj[0],.044,.51),40);
            require(between(16*sq(ll)/(qj[0]*sq(2-p)*(2-p)),.70,1.25),46);
            L D=(Sj[1]*wj[0]*(1+b)+Sj[0]*wj[1]*(1+b*sq(1-p*Fj[1])))/4;
            require(D.lo()>.36,41);
            L d2=sq(om)*Sj[0]/qj[0];
            require(between(d2,.048,.27),55);
            require((sq(qj[0])*Sj[0]).lo()>.375,56);
            require(between(16*sq(om)/sq(wj[0]),.76,1.35),57);
            require(smaller(C(1)-w,1.26),42);
            C sig=1+b*sq(X)*sq(u);
            require(bigger(sig,.965),43);
            C ratio=b*sq(1+b*sq(X))/(sq(hb)*(1-b*X)*sq(w*sig*D)*(w*sig*D));
            double xl=x.lo();
            static constexpr double Crows[5][8]={
             {75,135,260,630,1700,4500,9000,12000},
             {51,75,160,320,850,2100,5000,8000},
             {16,25,45,85,165,280,460,590},
             {8,10,12,17,23,35,50,62},
             {5,5,5,6,7,9,11,15}};
            int col=0;
            while(col<7&&xl>=ldexp(1.,col-7))col++;
            double bound=Crows[max(0,panel-15)][col];
            require(smaller(ratio/(panel==data.pan-1?b:sq(b)),bound),45);
            if(x.lo()<.0161){
                C cf=b*sq(rp/rc)/af2;
                C dq=cf*st.W*(1/S-beta*p)-wj[0]*(cf*st.V*(2-p*(F+Fj[0]))/(S*Sj[0])+p*b*zf/((1+b)*af2));
                C Ca2=-h*b*(rp/rc)*(1+b*sq(X))*st.B/(S*hb*af);
                require(smaller(Ca2,14)&&smaller(dq,5.5),44);
            }
            return;
        }
        if(mode==2){
            require((16*sq(om)*Sj[0]/(qj[0]*sq(2-p))).hi()<1.30,47);
            L ac=ah*d*om*p*Sj[0],ivw=1/sq(wj[0]);
            {
                L mag=ax.a*rel.a-b*sq(p)*G.a*sq(mu.a)*sq(Ca.a);
                if(x.c<.6){
                    L cf=b*sq(rp/rc.a)/af2;
                    L dq=cf*st.W.a*(1/S.a-beta.a*p)-wj[0]*
                         (cf*st.V.a*(2-p*(F.a+Fj[0]))/(S.a*Sj[0])+p*b*zf.a/((1+b)*af2));
                    mag=mag+b*p*sq(ll)*(dq+zf.a*Q/af2)*(q.a+qj[0]-z.a*Q);
                }else{
                    L S8=0,S16=0;
                    for(int i=0;i<16;i++){
                        S16=S16*v.a+1;if(i==7)S8=S16;
                    }
                    if(data.s==16){
                        L k=(1+u16.a)/(1+2*sq(u16.a));
                        S8=S8*k;S16=S16*k;
                    }
                    L Fh=b*(sq(X.a)*st.Vh.a-S16*(st.i-st.u));
                    L wh=b*(sq(X.a)*st.Wh.a-S16*(st.j-st.w));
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
            int near=x.c>.57*e.c;
            require((near?mu.a.lo()> .105:mu.a.hi()<-.105),50);
            L uu=(ax.a+iv(-.00011,.00011))/(sq(mu.a)+ax.a/16);
            L co=normm.a*rel.a/sq(q.a);
            L prin=uu*(sq(ll)/Q-co*oj[near]),oth=uu*(sq(ll)/Q-co*oj[1-near]);
            require((prin-iv(0,oth.mag())).lo()>.205,51);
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
        if(x.hi()>.015){
            require((q-(1-z)*qj[0]-z*qj[1]).mag()<Z.lo(),68);
        }
        require(norm(qq).lo()>(1+eps)*.024*v2.hi(),60);
        L normB=0;
        for(int i=0;i<2;i++)normB=normB+(sq(U)*(sq(ll)/Q-normm*rel*oj[i]/sq(q))).mag();
        require(sq(normB).hi()*v2.hi()<(1-eps)*10.*norm(qq).lo(),61);
        require(W.lo()>.93&&W.hi()<26,62);
        L gp0=2.5*H*4*shc*chc*j*x/sq(den)/root(af2)*ga*y;
        require(gp0.mag()<5.6,63);
        L c0=5*sq(shc)*j*x/sq(den)/root(af2)*ga*U/16;
        require(c0.mag()*(z.mag()+(1-z).mag())<.53,64);
        L xr=x+ch, Rr=sq(xr)+sq(ah)*x2;
        L zr=2*rp*x2/Rr;
        L del=sq(sh)*(xr+rp*x)/(Rr*(xr-(1-e)*x));
        L T0=.0025*del+.038*(A2+b*p/16);
        L co=sq(c0)*(sq(1-z.a)/T0+400*x2*sq(zf.a)*Rr/(2*rp));
        require(co.hi()<64,67);
        require(Hp.mag()<1.5,65);
        require(between(ga*root(af2),-.001,10),66);
    }
};

