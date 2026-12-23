#include "ball.hpp"
using B=Ball;
static constexpr int active=12;
inline bool wide(int k){return 3<=k&&k<=8;}
// Lee's factorization. Scale n -> n/2. The table at this stage is
// (2cos(theta_j))^-1 on the first half of the grid. At odd n it
// is the entire matrix with rows j, columns k, entries cos(k theta_j).
static void project(B*x,int n,const B*t,B*tmp){
    if(n==1)return;
    if(n%2){
        for(int k=0;k<n;k++){
            B s={};for(int j=0;j<n;j++)s+=x[j]*t[j*n+k];
            tmp[k]=s;
        }
        copy_n(tmp,n,x);return;
    }
    int h=n/2;
    for(int j=0;j<h;j++){
        tmp[j]=x[j]+x[n-1-j];
        tmp[j+h]=(x[j]-x[n-1-j])*t[j];
    }
    project(tmp,h,t+h,x);project(tmp+h,h,t+h,x);
    for(int k=0;k<h;k++){
        x[2*k]=tmp[k];
        x[2*k+1]=k+1<h?tmp[h+k]+tmp[h+k+1]:tmp[h+k];
    }
}
static void eval(B*x,int n,const B*t,B*tmp){
    if(n==1)return;
    if(n%2){
        for(int j=0;j<n;j++){
            B s={};for(int k=0;k<n;k++)s+=x[k]*t[j*n+k];
            tmp[j]=s;
        }
        copy_n(tmp,n,x);return;
    }
    int h=n/2;
    for(int k=0;k<h;k++){
        tmp[k]=x[2*k];
        tmp[h+k]=k?x[2*k+1]+x[2*k-1]:x[1];
    }
    eval(tmp,h,t+h,x);eval(tmp+h,h,t+h,x);
    for(int j=0;j<h;j++){
        B z=tmp[h+j]*t[j];x[j]=tmp[j]+z;x[n-1-j]=tmp[j]-z;
    }
}
// u=(1+x)/2, X=(u/(4-3u))^8.
// c -> k*c + 1/8*(1+x)*(1-3u/4)dc/dx.
// Input polynomial has at least one trailing zero (two before the first derivative).
static void radial(int n,const B*c,B*out,int k,B*d){
    d[n]=d[n-1]=B{};
    for(int i=n-1;i>0;i--)d[i-1]=B::integer(2*i)*c[i]+d[i+1];
    d[0]=d[0].half();
    Vec v(n);
    for(int i=0;i<n;i++){
        B t=d[i]+d[i+1].half();
        if(i)t+=(i==1?d[0]:d[i-1].half());
        v[i]=t.half().half().half();
    }
    // multiply v by 1 - 3u/4. Last coefficient before this product is
    // mathematically zero, even if it has a rounding radius.
    for(int i=0;i<n;i++){
        B t=v[i];
        if(i+1<n)t+=v[i+1].half();
        if(i)t+=(i==1?v[0]:v[i-1].half());
        B q=t.half().half();
        out[i]=(k==1?c[i]:c[i].twice())+v[i]-q-q.half();
    }
}
extern "C" {
void combine(int n,int m,const B*c,const B*g,B*y){
    for(int j=0;j<m;j++){
        B v={};for(int i=0;i<n;i++)v+=c[i]*g[i*m+j];y[j]=v;
    }
}
void jet(int a,int d,int n,const B*P,const B*g,B*T){
    // a=n_panel+1 output angles, d input angles, n radial degree +1 for V.
    // g is the state on the panel, with asymptotic column then n radial terms.
    Vec dd(n+1);
    for(int i=0;i<a;i++){
        auto at=[&](int k){return T+(k*a+i)*n;};
        for(int j=0;j<3;j++){
            B outer={},inner={};
            B *u=at(3+j);
            fill_n(u,n,B{});
            for(int t=0;t<d;t++){
                B v=P[(j*a+i)*d+t];
                if(v.iszero())continue;
                const B*x=g+t*(n+1);
                outer+=v*x[0];
                for(int l=0;l<n;l++)u[l]+=v*x[l+1];
            }
            inner=outer;for(int l=0;l<n;l++)inner+=u[l];
            *at(j)=outer;*at(9+j)=inner;
        }
        radial(n,at(3),at(6),2,dd.data());
        radial(n,at(4),at(7),2,dd.data());
        radial(n,at(6),at(8),1,dd.data());
    }
}
void masses(int n,const B*u,double*y){
    for(int j=0;j<n;j++)y[j]=u[j].upper();
}
// Sample all fields, then evaluate the expression from cleared.poly.
// end factors input E are 1/y (one on the first panel), y^2 and
// panel_r^2*y/panel_r (panel_r^2 on the first panel).
void tensor(int a,int d,int m,int n,const B*At,const B*Rt,const B*coef,
            const B*E,const B*X,const B*b,int nc,const B*constants,
            int nop,const int*op,int idx,B*Y){
    assert(a<=m&&d<=n&&a>0&&d>0&&nop>0&&0<=idx&&idx<15+nc+nop);
    Vec tmp(max(m,n)),z(max(m,n));
    // first angular direction
    Vec A(active*m*d);
    for(int k=0;k<active;k++)for(int j=0;j<(wide(k)?d:1);j++){
        for(int i=0;i<a;i++)z[i]=coef[(k*a+i)*d+j];
        fill(z.begin()+a,z.begin()+m,B{});
        eval(z.data(),m,At,tmp.data());
        for(int i=0;i<m;i++)A[(k*m+i)*d+j]=z[i];
    }
    // radial, then evaluate the polynomial
    Vec R(active*n),t(15+nc+nop);
    t[12]=*b;copy_n(constants,nc,t.data()+15);
    for(int i=0;i<m;i++){
        t[14]=E[3*i+1];
        for(int k=0;k<active;k++){
            if(wide(k)){
                B*y=R.data()+k*n;
                copy_n(A.data()+(k*m+i)*d,d,y);fill(y+d,y+n,B{});
                eval(y,n,Rt,tmp.data());
            }else t[k]=A[(k*m+i)*d];
        }
        t[2]=t[2]*E[3*i];t[11]=t[11]*E[3*i];
        for(int j=0;j<n;j++){
            for(int k=3;k<=8;k++)t[k]=R[k*n+j];
            t[5]=t[5]*E[3*i];t[13]=X[j];
            for(int s=0;s<nop;s++){
                auto q=op+3*s;
                B&v=t[15+nc+s];
                const B&u=t[q[1]],&w=t[q[2]];
                if(q[0]==2)v=u*w;
                else if(q[0]==1)v=u-w;
                else v=u+w;
            }
            Y[i*n+j]=t[idx]*E[3*i+2];
        }
        project(Y+i*n,n,Rt,tmp.data());
    }
    for(int j=0;j<n;j++){
        for(int i=0;i<m;i++)z[i]=Y[i*n+j];
        project(z.data(),m,At,tmp.data());
        for(int i=0;i<m;i++)Y[i*n+j]=z[i];
    }
}
}


// Coefficient manipulations after projection, keeping an explicit zero
// beyond the possible degree. s = +/-1 multiplies by (1+s*x)/2.
static void affine(int n,B*x,int stride,int s,B*tmp){
    for(int i=0;i<n;i++)tmp[i]=x[stride*i];
    assert(tmp[n-1].iszero());
    for(int i=0;i<n;i++){
        B z=i+1<n?tmp[i+1].half():B{};
        if(i)z+=i==1?tmp[0]:tmp[i-1].half();
        x[i*stride]=(s==1?tmp[i]+z:tmp[i]-z).half();
    }
}
// Evaluate the six radial mass vectors. The first panel is in y/r.
extern "C" void norms(int m,int n,const B*raw,const B*factor,int first,double*mass){
    int h=m+(first?2:0),d=n+8;
    Vec f(h*d),tmp(max(h,d));
    for(int i=0;i<m;i++){
        B a={},b={};
        for(int j=n-1;j>0;j--){
            a+=raw[i*n+j];b+=a;
            B z=-(b*(*factor)).twice().twice();
            if(i==0)z=z.half();
            if(j==1)z=z.half();
            f[i*d+j-1]=z;
        }
    }
    auto row=[&](int k){
        double*w=mass+k*d;
        fill_n(w,d,0.);
        for(int i=0;i<h;i++)for(int j=0;j<d;j++)w[j]+=f[i*d+j].upper();
        for(int j=0;j<d;j++){w[j]*=(1+0x1p-40);assert(isfinite(w[j]));}
    };
    assert(h<=512);
    for(int k=0;k<2;k++){
        if(first){
            int len=m+1+k;
            for(int j=0;j<d;j++)affine(len,f.data()+j,d,1,tmp.data());
        }
        row(k);
    }
    for(int k=0;k<6;k++){
        for(int i=0;i<h;i++)affine(n+k,f.data()+i*d,1,k<3?1:-1,tmp.data());
        if(k>=2)row(k);
    }
}


// Auxiliary rows for the geometric tables, the small-label test and
// Cauchy bounds for the coefficient family. Multiply by v^16 before
// taking absolute values, preserving cancellation.
extern "C" void extras(int a,int d,int n,const B*D,const B*g,const B*T,B*U){
    int N=n+16;
    Vec temp(N),tmp(N);
    for(int i=0;i<a;i++){
        auto z=[&](int k){return U+(k*a+i)*N;};
        auto at=[&](int k){return T+(k*a+i)*n;};
        for(int k=0;k<2;k++){
            B s={},t={};
            const B*f=at(3+k);
            for(int j=n-1;j>0;j--){
                s+=f[j];t+=s;
                z(k)[j-1]=-t.twice().twice();
            }
            z(k)[0]=z(k)[0].half();
        }
        B u={};
        for(int r=0;r<d;r++){
            B c=D[i*d+r];
            if(c.iszero())continue;
            u+=c*g[r*(n+1)];
            for(int j=0;j<n;j++)z(2)[j]+=c*g[r*(n+1)+j+1];
        }
        for(int k=2;k<10;k++){
            B*c=z(k);
            if(k!=2)copy_n(at(k==3?5:(k==9?6:k-1)),n,c);
            for(int j=0;j<(k==9?8:16);j++)affine(n+1+j,c,1,1,tmp.data());
            // For rational coordinates keep both second angular rows separate.
            
        }
    }
}


extern "C" void extract(int rows,int m,const B*g,B*E){
    for(int i=0;i<rows;i++){
        const B*v=g+i*m;
        B s={},w={};
        for(int j=0;j<m-1;j++){
            s+=v[j+1];w+=B::integer(j*j+8)*v[j+1];
        }
        E[i*3]=v[0];E[i*3+1]=s+v[0];E[i*3+2]=w.half().half();
    }
}

