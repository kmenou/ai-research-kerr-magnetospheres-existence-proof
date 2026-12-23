#pragma once
#include "differential.hpp"
struct Real {
    const Data &P,&Dtab;
    L b;
    double delta=.0001,du=-1.,de=-1.,j=1.5,loss=1.;
    bool debug=false;
    using M5=array<array<L,5>,5>;
    M5 form(L a,L Y,int panel,int chart=-1,L arg=0)const {
        v2=0;vt=1;
        L e=(1-b)/(1+b),rp=1+e,h0=(1+b)/2,d=root(b),ak=d/h0;
        L ymax=ldexp(1.,panel-17);
        L y=panel>=17&&P.pan==20?(panel==19?(30+2*Y)/32:panel==18?(25+3*Y)/32:(19+3*Y)/32):panel==18 ? (29+3*Y)/32 : panel==17 ? (21+5*Y)/32 : panel==0 ? ymax*(Y+1)/2 : ymax*(Y+3)/4;
        L p=y*y,k0=d*y;
        L x=sq(sq(sq(a))),x2=x*x;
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
        bool inner=x.c>.8*e.c;
        int n=inner?1:0,m=1-n;
        L sig=inner?1:-1;
        L rmA=inner?(rc+rp*x)*Rc/(x2*(rc-(1-e)*x)):2*rp*Rc/sq(sh);
        L rn=inner?zr:1-zr;
        // Zeta and angular partials of the reference.
        State st=P.state(panel,C(v),Y);
        State stj=Dtab.state(panel,C(v),Y);
        L Fj[2]={1+b*st.u,1+b*st.i},wj[2]={1+b*st.w,1+b*st.j},Sj[2],qj[2];
        for(int i:{0,1}){
            Sj[i]=Fj[i]*(2-p*Fj[i]);
            qj[i]=wj[i]*(1/Sj[i]-(i?b/(1+b):L(0))*p);
        }
        L F=Fj[0]+b*sq(X)*st.V.a,w=wj[0]+b*sq(X)*st.W.a;
        L t=p*F,S=F*(2-t),s=p*S,h=1-bet*s;
        L q=w*(1/S-bet*p);
        L df,dw;
        if(inner){
            L v8=(1+v)*(1+sq(v))*(1+sq(sq(v)));
            L cf=b*sq(Rc)/(x2*rc*(rc-(1-e)*x));
            df=cf*(-(1+X)*st.V.a+st.Vh.a/v8);
            dw=cf*(-(1+X)*st.W.a+st.Wh.a/v8);
        }else{
            L cf=b*sq(rp/rc)/sq(ar);
            df=cf*st.V.a;dw=cf*st.W.a;
        }
        L dq=dw*(1/S-bet*p)-wj[n]*(df*(2-p*(F+Fj[n]))/(S*Sj[n])-sig*p*b*rmA/(1+b));
        L xa=-b*X*(1+b*sq(X))/h0;
        L Fa=xa*ti*st.B.a,wa=xa*ti*stj.Vh.a;
        L qrA=wa*(1/S-bet*p)-w*(2*(1-t)*Fa/sq(S)+bp*ti*p);
        L ca=xa*st.B.a*h/S; // C/alpha
        D XX(X,X*lamx),FF(F,Fa*A),BB(st.B.a,lamx*(stj.Wh.a-st.B.a));
        D Ss=FF*(2-p*FF);
        D ca0=-b*XX*(1+b*sq(XX))*BB*(1-D(bet,brz)*p*Ss)/(h0*Ss);
        D cz=ca0*D(ga,ga*chi*Z2)/d; // normalized radial velocity
        L az=A*(dq+rmA*(qj[n]-qj[m])); // (q-r.q)/alpha
        L azp=qrA-zt*(qj[1]-qj[0])-chi*az;
        // Enclose the true base and its derivatives.
        double ta=.002,td=.20;
        if(x.lo()>=.008){ta=6e-9;td=6e-7;}
        else if(A.lo()>0){
            ta=min(ta,6.e-13/A.lo());
            td=min(td,6.e-11/A.lo());
        }
        D ab(fat(az,ta*loss),-H*fat(azp,td*loss));
        D cb(fat(cz.a,5.e-6*loss),-H*fat(cz.d,6.e-4*loss));
        L Dr=fat(ti*A*(ca+bp*(1-t)),4.e-10*loss);
        L qr=fat(qrA*A,5.e-11*loss);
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
        for(int k=0;k<5;k++){
            sa.v[k].d=H*chi*sa.v[k].a+1.25*Hpa*ti*k0*vv.v[k].a+
                       H*zt*(ej[1].v[k].a-ej[0].v[k].a);
        }
        sa.mask=31;
        // State box for the entire segment. F_D=S/h.
        double rad=(du<0?delta:du), re=(de<0?delta:de);
        L deltaD=symb(rad,0),deltaQ=symb(delta,1);
        L F1=fat(F+(S/h)*deltaD,6*rad*rad+1.2e-11*loss);
        L q1=fat(q,1.e-12*loss)+deltaQ;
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
        Jet qo(fat(qj[0],1.e-12*loss)+symb(re,2),ej[0]),qi(fat(qj[1],1.e-12*loss)+symb(re,3),ej[1]);
        Jet la=D(.5)*inv(qo+qi), om=la*qo;
        Jet cc=Jet(1.)-D(ak*k0*y)*(S1*om);
        Jet G1=S1*inv(sq(Jet(1.)-(bt*p)*S1));
        Jet common=inv(q2);
        Jet Amed=D(.5)*common*(D(-2/h0)*om+D(sq(ak)*p)*(sq(om)*S1)+(4*Tz)*(sq(la)*qo*qi));
        out=out+avg(Amed.q);
        Jet J0=sq(la)*common;
        out=out-(.5*J0.a)*sq(sa)-ab*(sa*avg(J0.v))-(.5*sq(ab))*avg(J0.q);
        Jet Zed=sq(Jet(.5*zd)-om);
        Jet Ubar=common*(Zsq*(sq(cc)*inv(sq(Jet(1.)-(bt*p)*S1)))-Usq*(Zed*G1));
        D wc=gaD*y*bea;
        Lin deltaW=wh+(wc*p)*avg(FF1.v);
        out=out+(.5*Ubar.a)*sq(deltaW)+cb*(avg(Ubar.v)*deltaW)+(.5*sq(cb))*avg(Ubar.q)+(avg(Ubar.a,0)*k0*cb*wc*p)*avg(FF1.q);
        auto ft=[&](L B,std::array<double,18> c){
            L den=1+B*p,r=p/den;
            L val=0,dz=0;
            for(int k=8;k>=0;--k){
                dz=zr*dz+val;
                val=zr*val+op(c[k])+r*op(c[k+9]);
            }
            return (chi*val+A*zt*dz)/den;
        };
        L tilt[2];
        tilt[0]=ft(op(2.3),{8.475,2.544,18.582,-24,24,24,-20.497,-3.557,24,-24,-13.108,-11.059,-24,3.61,-24,-24,-24,-9.177});
        tilt[1]=-ft(op(4.),{1.351,4.687,-17.56,24,-24,-24,8.591,24,-17.985,-0.584,3.916,24,24,-0.136,24,24,24,24});
        M5 Q;
        L div=Hp+H*chi;
        for(int i=0;i<5;i++)for(int k=i;k<5;k++){
            D z=out.a[i][k];
            Q[i][k]=Q[k][i]=z.d-div*z.a;
        }
        for(int k=0;k<2;k++)Q[3+k][3+k]=Q[3+k][3+k]+(k==n?ga2:L(1))*tilt[k];
        if(debug){
            cerr<<"x "<<x<<" y "<<y<<" A "<<A<<" za "<<Z<<" ab "<<ab<<" cb "<<cb<<" H "<<H<<endl;
            cerr<<"Tz "<<Tz<<" F "<<Fh<<" q "<<qfull.a<<" qm "<<qj[m]<<" |C|/A "<<ca0<<" vv "<<vv.v[3+n]<<endl;
            for(int i=0;i<5;i++){for(int k=0;k<5;k++)cerr<<Q[i][k]<<" ";cerr<<endl;}
        }
        return Q;
    }
};

