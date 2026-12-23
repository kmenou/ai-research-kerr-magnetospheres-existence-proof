#include "box.hpp"
#include <cstring>
#if defined(NDEBUG)
#error assertions_required
#endif
constexpr int K=16;
struct Cell {
    double y,h,rem[4],w[4][K][2];
};
static_assert(sizeof(Cell)==sizeof(double)*(6+8*K));
struct Polys{
    L p[K];
    Polys(L z){
        assert(abs(z.c)+z.r<=1.&&z.r>=0&&z.s==0&&z.e==0&&z.t==0&&z.u[0]==0);
        L c[K]={1,z.c},d[K]={0,z.r};
        p[0]=1;p[1]=z;
        for(int i=2;i<K;i++){
            c[i]=2*z.c*c[i-1]-c[i-2];
            d[i]=2*z.c*d[i-1]+2*z.r*c[i-1]-d[i-2];
            p[i]=fat(L(c[i].c,d[i].c),2*(c[i].e+d[i].e)+.5*i*i*i*i*z.r*z.r);
        }
        for(auto x:p)assert(x.mag()<100);
    }
    L value(const Cell& c,int i) const{
        double v=0,r=0,s=0,e=0,total=0;
        for(int k=0;k<K;k++){
            auto [x,y]=c.w[i][k];auto &t=p[k];
            v+=t.c*x;r+=t.r*x;s+=t.c*y;
            e+=t.e*abs(x)+(t.e+abs(t.r))*abs(y);
            total+=(abs(t.c)+abs(t.r)+t.e)*(abs(x)+abs(y));
        }
        assert(total<1.e4);
        return L(v,r,s,0,(1+eps)*(e+c.rem[i])+eps*total+1.e-11);
    }
};
struct Enclosure{
    int version; vector<Cell> table;
    explicit Enclosure(int i,const string& name):version(i){
        ifstream f(name,ios::binary);assert(f);
        long double u=0;
        Cell c;
        while(f.read(reinterpret_cast<char*>(&c),sizeof(c))){
            assert(c.y-c.h==u&&c.h>0&&c.h<.01);
            assert(long(c.y*0x1p48)*0x1p-48==c.y&&long(c.h*0x1p48)*0x1p-48==c.h);
            u=c.y+c.h;assert(u<=1);
            for(auto x:c.rem)assert(x>=0&&x<1e-3);
            table.push_back(c);
        }
        assert(u==1&&f.eof()&&f.gcount()==0);
    }
    L parameter(L z)const{
        if(version==14)return 11*(5+z)/(60+10*z);
        if(version==10)return 21*(16+3*z)/(400+51*z);
        if(version==3)return 71*(20+7*z)/(200*(20-7*z)+71*(20+7*z));
        if(version==4)return (4+z)/8;
        if(version==5)return 89*(5+z)/(625+53*z);
        if(version==6)return (5+2*z)/(55-18*z);
        throw logic_error("version");
    }
    double ratios(L z,int n,vector<double>&G)const{
        Polys T(z);
        L b=parameter(z);
        vector<double> U(n,0);
        G.assign(n,10);
        for(auto& c:table){
            L A[4];
            for(int j=0;j<4;j++)A[j]=fat(1+b*T.value(c,j),1.e-9);
            auto [F,W,I,V]=A;
            L p=sq(L(c.y,0.,c.h)),angle=p*F;
            L O=F*(2-angle),H=I*(2-p*I);
            L g=sq(2/(W+O*V*(1/H-p*b/(1+b))));
            assert(g.lo()>.2&&g.hi()<4);
            int a=max(0,min(n-1,int(angle.lo()*n)));
            int d=min(n-1,max(0,int(angle.hi()*n)));
            double l=g.lo(),u=g.hi();
            for(int j=a;j<=d;j++){G[j]=min(G[j],l);U[j]=max(U[j],u);}
        }
        double D=1;
        for(int j=0;j<n;j++){
            assert(G[j]<=U[j]);
            D=max(D,(1+eps)*U[j]/G[j]);
        }
        return D;
    }
};
#ifdef SURVEY
int main(int argc,char*argv[]){
    assert(argc==5);
    Enclosure Q(atoi(argv[1]),argv[2]);
    int n=atoi(argv[3]),k=atoi(argv[4]);
    vector<double> G;
    for(int j=0;j<k;j+=max(1,k/16)){
        for(int i=0;i<4;i++){
            L z=(L(2*j+1-k,(1./(1<<(2*i))))/k);
            L b=Q.parameter(z);
            double D=Q.ratios(z,n,G);
            if(!i)cout<<setw(9)<<b.c<<" ";
            cout<<setw(9)<<1e6*(D-1)<<" ";
        }
        cout<<endl;
    }
}
#endif


#ifndef SURVEY
constexpr int N=4096;
int cases=0,levels[21]={},skipped=0;
double ratios[5]={},worstB=1;
int sep=100000,worstInt=0;
struct Mat{double a,b,c,d;};
static_assert(sizeof(Mat)==32);
Mat T[21][N];
using F=long double;
static_assert(numeric_limits<F>::digits>=63 && numeric_limits<F>::is_iec559);
struct State {
    F u=1,v=0,r=0,s=0;
    void step(Mat m,F g,bool reverse=false){
        F a=m.a,b=m.b/g,c=m.c*g,d=m.d;
        if(reverse){
            swap(a,d);b=-b;c=-c;
        }
        F X=a*u+b*v,Y=c*u+d*v;
        F S=abs(u)+abs(v)+r+s+1.e-200L;
        F R=(1+0x1p-46L)*(abs(a)*r+abs(b)*s)+0x1p-47L*(abs(a*u)+abs(b*v))+1.e-29L*S;
        F Q=(1+0x1p-46L)*(abs(c)*r+abs(d)*s)+0x1p-47L*(abs(c*u)+abs(d*v))+1.e-29L*S;
        u=X;v=Y;r=R;s=Q;
        assert(S<1.e8L&&S>0&&R>=0&&Q>=0);
    }
    int sign() const{return (u>r)-(u< -r);}
};
void forward(const vector<double>&G,int k,int target){
    levels[k]++;
    State w;
    int prev=1,at=0,count=0;
    for(int i=0;i<N;i++){
        w.step(T[k][i],G[i]);
        int d=w.sign();
        if(!d)continue;
        int gap=i+1-at;
        worstInt=max(worstInt,gap);
        assert(gap==1||(gap<=4&&at>=8));
        if(d!=prev) count++;
        at=i+1;prev=d;
    }
    if(at!=N||count!=target){
        cerr<<"forward "<<k<<" last "<<at<<" count "<<count<<" target "<<target<<" wall "<<w.u<<" +- "<<w.r<<endl;
        throw logic_error("forward");
    }
    worstB=min(worstB,double(abs(w.u)-w.r));
}
struct Cross{int l,r;};
vector<Cross> backward(const vector<double>&G,int k,int target){
    levels[k]++;
    State w{0,-1./N,0,0};
    int prev=1,at=N;
    vector<Cross> roots;
    for(int i=N-1;i>=8;i--){
        w.step(T[k][i],G[i],true);
        int d=w.sign();
        if(!d)continue;
        int gap=at-i;
        worstInt=max(worstInt,gap);
        if(gap>4)cerr<<"k "<<k<<" i "<<i<<" gap "<<gap<<" w "<<w.u<<" +- "<<w.r<<endl;
        assert(gap<=4);
        if(i==N-1)assert(d==prev);
        if(d!=prev){
            roots.push_back({N-at,N-i});
            if(int(roots.size())==target)return roots;
        }
        at=i;prev=d;
    }
    throw logic_error("backward");
}
void test(const vector<double>&G,int cubic){
    for(int k=0;k<9;k++)forward(G,k,(k+1)/2);
    auto a=backward(G,9,3),b=backward(G,10,3);
    auto c=backward(G,11,4),d=backward(G,12,4);
    for(int j=0;j<3;j++){
        sep=min(sep,min(a[j].l,b[j].l)-max(c[j].r,d[j].r));
        sep=min(sep,min(c[j+1].l,d[j+1].l)-max(a[j].r,b[j].r));
    }
    assert(sep>0);
    if(cubic>=13)forward(G,cubic,1-cubic%2);else skipped++;
}
void study(const Enclosure& Q,double z,double dz,int dep){
    L x(z,dz),b=Q.parameter(x);
    int cubic;
    if(b.lo()>.136&&b.hi()<.167)cubic=-1;
    else if(b.c<.15)cubic=(b.hi()<.119?15:17);
    else cubic=b.lo()>.22?14:(b.lo()>.18?16:18);
    // Never skip a test outside the strict interior of the previous interval
    vector<double> G;
    double D=Q.ratios(x,N,G);
    int l=cubic>=17?2:(cubic>=15?1:0);
    double lim[]={1.00209999,1.00049999,1.00019999};
    if(D>lim[l]||b.hi()>.15&&b.lo()<.15&&cubic!=-1){
        if(dep==0)cerr<<"too wide "<<b<<" D "<<D<<" requested "<<lim[l]<<" cubic "<<cubic<<endl;
        assert(dep>0);
        study(Q,z-dz/2,dz/2,dep-1);study(Q,z+dz/2,dz/2,dep-1);
    }else{
        ratios[l]=max(ratios[l],D);
        cases++;
        if(cases==1||cases%32==0)cout<<"cell "<<cases<<" z "<<x<<" b "<<b<<" D "<<D<<" test "<<cubic<<endl;
        try{test(G,cubic);}catch(...){
            cerr<<"failed z "<<x<<" b "<<b<<" D "<<D<<endl;throw;
        }
    }
}
int main(int argc,char*argv[]){
    assert(argc==4&&fegetround()==FE_TONEAREST);
    ifstream f(argv[3],ios::binary);
    assert(f.read(reinterpret_cast<char*>(T),sizeof(T))&&f.peek()==EOF);
    for(auto&R:T)for(Mat m:R)assert(max({abs(m.a),abs(m.b),abs(m.c),abs(m.d)})<2);
    int v=atoi(argv[1]);Enclosure Q(v,argv[2]);
    cout<<setprecision(12)<<"chart "<<v<<" size "<<Q.table.size()<<endl;
    constexpr int M=64;
    for(int i=0;i<M;i++)study(Q,(2*i+1-M)/double(M),1./M,9);
    if(v==6){
        vector<double> G;
        for(int i=0;i<2;i++){
            L z=i ? -.375:-1.;
            double D=Q.ratios(z,N,G);
            cout<<"extra "<<z.c<<" at "<<Q.parameter(z)<<" D "<<D<<endl;
            assert(D<1.00005999);
            forward(G,19+i,1-i);
        }
    }
    cout<<"levels";
    for(int n:levels)cout<<" "<<n;
    cout<<"  overlap "<<skipped<<endl;
    cout<<"ratios "<<ratios[0]<<" "<<ratios[1]<<" "<<ratios[2]<<endl;
    cout<<"wall margin "<<worstB<<" largest gap "<<worstInt<<" separation "<<sep<<endl;
    cout<<"Sturm tests passed on "<<cases<<" spin cells"<<endl;
}
#endif

