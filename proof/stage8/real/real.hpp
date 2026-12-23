#pragma once
#include "differential.hpp"
struct Real {
    const Data &P,&Dtab;
    L b,d;
    double delta=.0001,du=-1.,de=-1.,j=1.5,loss=1.;
    bool debug=false;
    using M5=array<array<L,7>,7>;
    M5 form(L a,L Y,int panel,int chart=-1,L arg=0)const {
        v2=0;vt=1;
        L e=(1-b)/(1+b),rp=1+e,h0=(1+b)/2,ak=d/h0;
#ifdef REAL_SMALL
        L y=Y;
#else
        L ymax=ldexp(1.,1-P.pan+panel);
        L y=panel==0?ymax*(Y+1)/2:ymax*(Y+3)/4;
#endif
        L p=y*y,k0=d*y;
#ifdef REAL_SMALL
        L x=a,x2=x*x;
#else
        L x=sq(sq(sq(a))),x2=x*x;
#endif
        L sh=e*(1-x2)*.5,ch=e*(1+x2)*.5;
        L rc=x+ch,Rc=sq(rc)+sq(ak)*x2, ar=sh/Rc,A=x*ar;
        L zr=2*rp*x2/Rc,bet=b*zr/(1+b);
        L chi=1-2*rc*ar*sh/ch, ti=sh/ch; // alpha_rho/alpha, tanh(zeta)
        L zt=-4*rp*x*rc*ti/Rc; // z_rho / alpha
        L bp=-4*rp*b*x*rc/((1+b)*Rc); // beta_zeta / alpha
        L brz=bp*A*ti;
        L lamx=-sq(sh)/(rc*ch);
        L X=x*rp/rc, v=a*root(root(root(rp/rc)));
        L j2=sq(op(j)),den=sq(sh)+j2*x2;
        L H=(sq(sh)-j2*x2)/den,Hpa=4*j2*sh*x*Rc/sq(den),Hp=Hpa*A;
        L gg=1.25*Hp*ti, gpa=-2.5*H*Hpa;
        L A2=sq(A);
        L ga,Z,U;
        if(chart>=0){
            L w=1/root(1+sq(arg));
            Z=chart?arg*w:w; U=4*(chart?w:arg*w);
            ga=iv(0,(1+eps)*sqrt((A2+b*p/16).hi()));
        }else {
            ga=root(A2+b*p/16);Z=A/ga;U=k0/ga;
        }
        L ga2=A2+b*p/16,Z2=sq(Z),Y2=sq(U)/16;
        bool inner=x.c>.26;
        int n=inner?1:0,m=1-n;
        L sig=inner?1:-1;
        L rmA=inner?(rc+rp*x)*Rc/(x2*(rc-(1-e)*x)):2*rp*Rc/sq(sh);
        L rn=inner?zr:1-zr;
        // Zeta and angular partials of the reference.
#ifdef REAL_SMALL
        L F=fat(1.,.00045),t=p*F,S=F*(2-p*F),h=1-bet*p*S;
        L q=fat(1/(2-p),.00160);
        L qj[2]={fat(1/(2-p),.00025),q};
        L ajet=tight(fat(0.,.012),-1.,1.);
        L ajet2=fat(0.,.030);
        double aq=A.mag();
        double u0=inner?.13:7.;
        if(inner&&aq*u0<.012)ajet=fat(0.,aq*u0*(1+eps));
        if(inner&&ti.mag()<.2)ajet2=fat(0.,(.012*ti.mag()+ajet.mag())*(1+4*eps));
        D ab(ajet,ajet2),cb(ga*fat(0.,.081),ga*fat(0.,.15));
        L Dr=fat(0.,.0012), qr=fat(0.,.0051);
#else
        State st=P.state(panel,C(v),Y);
        State stj=Dtab.state(panel,C(v),Y);
        L Fj[2]={1+st.u,1+st.i},wj[2]={1+st.w,1+st.j},Sj[2],qj[2];
        for(int i:{0,1}){
            Sj[i]=Fj[i]*(2-p*Fj[i]);
            qj[i]=wj[i]*(1/Sj[i]-(i?b/(1+b):L(0))*p);
        }
        L F=Fj[0]+sq(X)*st.V.a,w=wj[0]+sq(X)*st.W.a;
        L t=p*F,S=F*(2-t),s=p*S,h=1-bet*s;
        L q=w*(1/S-bet*p);
        L df,dw;
        if(inner){
            L v8=(1+v)*(1+sq(v))*(1+sq(sq(v)));
            L cf=sq(Rc)/(x2*rc*(rc-(1-e)*x));
            df=cf*(-(1+X)*st.V.a+st.Vh.a/v8);
            dw=cf*(-(1+X)*st.W.a+st.Wh.a/v8);
        }else{
            L cf=sq(rp/rc)/sq(ar);
            df=cf*st.V.a;dw=cf*st.W.a;
        }
        L dq=dw*(1/S-bet*p)-wj[n]*(df*(2-p*(F+Fj[n]))/(S*Sj[n])-sig*p*b*rmA/(1+b));
        L xa=-X*(1+b*sq(X))/h0;
        L Fa=xa*ti*st.B.a,wa=xa*ti*stj.Vh.a;
        L qrA=wa*(1/S-bet*p)-w*(2*(1-t)*Fa/sq(S)+bp*ti*p);
        L ca=xa*st.B.a*h/S; // C/alpha
        D XX(X,X*lamx),FF(F,Fa*A),BB(st.B.a,lamx*(stj.Wh.a-st.B.a));
        D Ss=FF*(2-p*FF);
        D ca0=-XX*(1+b*sq(XX))*BB*(1-D(bet,brz)*p*Ss)/(h0*Ss);
        D cz=ca0*D(ga,ga*chi*Z2)/d; // normalized radial velocity
        L az=A*(dq+rmA*(qj[n]-qj[m])); // (q-r.q)/alpha
        L azp=qrA-zt*(qj[1]-qj[0])-chi*az;
        // Enclose the true base and its derivatives.
        // The jets ab, cb are trial values. The error is integrated
        // against two extra variables at the end of the calculation.
        D ab(az,-H*azp),cb(cz.a,-H*cz.d);
        L Dr=fat(ti*A*(ca+bp*(1-t)),1.e-9*loss);
        L qr=fat(qrA*A,1.e-10*loss);
#endif
        L betaR=-H*brz;
        L tz=2*rp*(rc+rp*x)/(rc-(1-e)*x);
        D Tz(tz,-H*tz*lamx*(rc/(rc-(1-e)*x)-rc/(rc+rp*x)));
        D bt(bet,betaR);
        D bea(bp,-H*bp*(chi-1-lamx)); // d_rho log |beta'/alpha|
        D gaD(ga,-H*chi*Z2*ga);
        D Zsq(Z2,-2*H*chi*Z2*Y2),Usq(sq(U),2*H*chi*Z2*sq(U));
        D zd(zr,-H*A*zt);
        // The four state directions used in the jets.
        Lin u(0,D(1.,gg));
        Lin vv=Lin(1,D(Z,gg*Z))+Lin(3+n,D(U*rn/16,gg*U*rn/16))+
                Lin(3+m,D(U*ga*Z2*rmA/16,gg*U*ga*Z2*rmA/16));
        Lin wh(2,D(1.,gg+Hp+H*Y2*chi));
        wh=wh+Lin(0,D(0.,y*ga*gpa));
        Lin ej[2];
        ej[n]=Lin(3+n,D(ga));ej[m]=Lin(3+m,D(1.));
        Lin sa=Lin(1,D(U))-D(Z*rn)*Lin(3+n,D(1.))-D(Z*ga*Z2*rmA)*Lin(3+m,D(1.));
        for(int k=0;k<7;k++){
            sa.v[k].d=H*chi*sa.v[k].a+1.25*Hpa*ti*k0*vv.v[k].a+
                       H*zt*(ej[1].v[k].a-ej[0].v[k].a);
        }
        sa.mask=31;
        // State box for the entire segment. F_D=S/h.
        double rad=(du<0?delta:du), re=(de<0?delta:de);
        L deltaD=symb(rad,0),deltaQ=symb(delta,1);
        L F1=fat(F+(S/h)*deltaD,4*rad*rad+1.e-10*loss);
        L q1=fat(q,1.e-10*loss)+deltaQ;
        L Rf=-H*Dr+gg*deltaD;
        L Rq=-H*qr+gg*deltaQ;
        L s1=F1*(2-p*F1);
        L Fr=s1/(1-bet*p*s1)*(Rf-betaR*(1-p*F1));
        D Fh(F1,Fr),Sh=Fh*(2-p*Fh),hh=1-bt*p*Sh;
        Jet FF1(Fh,(Sh/hh)*u,((1-p*Fh)*Sh/(hh*sq(hh)))*sq(u));
        Jet qfull(D(q1,Rq),vv);
        Jet Ss0=FF1*(Jet(2.)-D(p)*FF1);
        // Exact Hessian of the neutral term.
        D qb0=inv(qfull.a), u1=(1.-p*Fh)/hh;
        D u2=p*Sh/sq(hh)+2*sq(u1)*(1.-bt*p*Sh/hh);
        Quad out=avg((.5*qb0/Sh)*(u2*sq(u)+(2*u1*qb0)*(u*vv)+sq(qb0)*sq(vv)));
        // For the remaining coefficients take a derivative scaled by d*y.
        Jet S1=Ss0.scaled(k0), q2=qfull.scaled(k0);
        Jet qo(fat(qj[0],1.e-10*loss)+symb(re,2),ej[0]),qi(fat(qj[1],1.e-10*loss)+symb(re,3),ej[1]);
        Jet la=D(.5)*inv(qo+qi), om=la*qo;
        Jet common=inv(q2);
        Jet Amed=D(.5)*common*(D(-2/h0)*om+D(sq(ak)*p)*(sq(om)*S1)+(4*Tz)*(sq(la)*qo*qi));
        out=out+avg(Amed.q);
        // Jet in the direction L times (u,v,E), L=k times a or c.
        // Multiplication by the increment and its radial derivative is
        // enclosed separately in the two load directions, via slots 5 and 6.
        D da(fat(0.,3.e-6*loss),fat(0.,4.e-4*loss));
        D dc(fat(0.,1.e-6*loss),fat(0.,1.6e-4*loss));
        auto load=[&](int i,D z,D dz){
            return Jet(i==0?qo.a:qi.a,z*ej[i]+Lin(5+i,dz));};
        D ba=ab*k0+da,bc=cb*k0+dc;
        Jet la1=D(.5)*inv(load(0,ab,da)+load(1,ab,da));
        Jet J0=sq(la1)*inv(qfull.scaled(ba));
        out=out-(.5*J0.a)*sq(sa)-(sa*avg(J0.v))-D(.5)*avg(J0.q);
        Jet qo2=load(0,cb,dc),qi2=load(1,cb,dc);
        Jet om2=D(.5)*qo2*inv(qo2+qi2);
        Jet cc2=Jet(1.)-D(ak*k0*y)*(Ss0.scaled(bc)*om2);
        Jet G2=Ss0.scaled(bc)*inv(sq(Jet(1.)-(bt*p)*Ss0.scaled(bc)));
        Jet Zed=sq(Jet(.5*zd)-om2);
        Jet Ubar=inv(qfull.scaled(bc))*(Zsq*(sq(cc2)*inv(sq(Jet(1.)-(bt*p)*Ss0.scaled(bc))))-Usq*(Zed*G2));
        D wc=gaD*y*bea;
        Lin deltaW=wh+(wc*p)*avg(FF1.v);
        out=out+(.5*Ubar.a)*sq(deltaW)+(avg(Ubar.v)*deltaW)+D(.5)*avg(Ubar.q)+(avg(Ubar.a,0)*bc*wc*p)*avg(FF1.q);
        L theta[2]={op(j>1.4?4.:2.3),op(j>1.4?0.:1.45)};
        L phi[2]={op(j>1.4?4.:2.5),op(j>1.4?1.2:1.05)};
        L tilt[2]={(chi*(theta[0]+theta[1]*zr)+theta[1]*A*zt)/(1+op(2.3)*p),
                   -(chi*(phi[0]+phi[1]*zr)+phi[1]*A*zt)/(1+4*p)};
        M5 Q;
        L div=Hp+H*chi;
        for(int i=0;i<7;i++)for(int k=i;k<7;k++){
            D z=out.a[i][k];
            Q[i][k]=Q[k][i]=z.d-div*z.a;
        }
        for(int k=0;k<2;k++)Q[3+k][3+k]=Q[3+k][3+k]+(k==n?ga2:L(1))*tilt[k];
        for(int k=5;k<7;k++)Q[k][k]=Q[k][k]+op(.02);
        if(debug){
            cerr<<"x "<<x<<" y "<<y<<" A "<<A<<" za "<<Z<<" ab "<<ab<<" cb "<<cb<<" H "<<H<<endl;
            cerr<<"Tz "<<Tz<<" F "<<Fh<<" q "<<qfull.a<<" qm "<<qj[m]<<" vv "<<vv.v[3+n]<<endl;
            for(int i=0;i<7;i++){for(int k=0;k<7;k++)cerr<<Q[i][k]<<" ";cerr<<endl;}
        }
        return Q;
    }
};

