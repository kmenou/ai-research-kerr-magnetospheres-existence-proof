#include "box.hpp"
#include <cstring>
#if defined(NDEBUG)
#error assertions_required
#endif
constexpr int K=24;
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
     L center,scale; int version; vector<Cell> table;
    explicit Enclosure(int i,const string& name):version(i){
        ifstream f(name,ios::binary);assert(f);
        double w[2]; f.read((char*)w, sizeof(w)); assert(f); center=op(w[0]);scale=op(w[1]);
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
    void verify() const {
        int n=version;
        assert(n>=32 && n<=1024 && (n&(n-1))==0);
        double err=0.,lin=0.,gmin=2.,gmax=-2.,lo=1.e30,hi=-1.e30;
        for(int i=0;i<n;i++){
            L z((2*i+1-n)/double(n),1./n);
            Polys T(z);
            L d=center*(1+scale*z)/(1-scale*z),b=d*d;
            L u0=op(.60)*d,u1=op(.433)-op(.79)*d-op(.74)*b;
            for(auto& c:table){
                L V[4];
                for(int j=0;j<4;j++)V[j]=T.value(c,j);
                auto [u,w,r,v]=V;
                L y(c.y,0,c.h),p=y*y;
                L F=1+b*u,I=1+b*r,W=1+b*w,H=1+b*v;
                L S=F*(2-p*F),R=I*(2-p*I);
                L h=w+v+(u-r)*(2-p*(I+F))*H/R-S*H*p/(1+b);
                L G=-h*(1+b*h/4)/((1+b*h/2)*(1+b*h/2));
                L res=G-u0-u1*p*S;
                err=max(err,res.mag());
                gmin=min(gmin,G.lo());gmax=max(gmax,G.hi());
                L rotation=(w-h/2)/(1+b*h/2);
                lin=max(lin,rotation.mag());
                if(p.lo()>0.001){
                    L e=rotation/(p*(2-p));lo=min(lo,e.lo());hi=max(hi,e.hi());
                }
                assert(F.lo()>.97 && F.hi()<1.03 && W.lo()>.97 && W.hi()<1.03 && S.lo()>.97);
            }
        }
        cout<<table.size()<<" cells, "<<n<<" spin intervals. Scaled G ["<<gmin<<","<<gmax<<"]  error "<<err<<"  rotation "<<lin<<" weighted "<<lo<<" "<<hi<<endl;
        assert(err<.019);
    }
};
int main(int argc,char**argv){
    assert(argc==3 && fegetround()==FE_TONEAREST);
    Enclosure S(atoi(argv[2]),argv[1]);
    S.verify();return 0;
}
