// Independent certificate checker for Disk123. Written from the mathematical
// specification, not from the original C++ implementation. C++20, GCC/Clang.
// All decisions use outward-rounded dyadic arithmetic or exact integers.
// Build: g++ -std=c++20 -O3 Disk123_verify.cpp -o disk123_verify
// Run:   ./disk123_verify
// Optional: ./disk123_verify geometry.txt fees.txt
// The latter mode checks the supplied files byte-for-byte against the embedded originals.
// The sole use of floating point in a proof calculation is a square-root initial
// guess, which is adjusted and verified by exact integer comparisons.
// PASS certifies the finite numerical obligations, not a machine formalization
// of the manuscript's analytic deductions. Every unresolved interval is a failure.
// Data source: https://github.com/xuda-ye-math/Disk123 (Pseudo-Proofs/certificate/data).
// geometry.txt SHA-256: 74677b3652226509d77ac3d44f64d0c5991e18be316c0136ea515479f6b35924
// fees.txt SHA-256: d45a22b2ba3555279d1e7982201e4b6b521b67c006c24f098a094d7b40c956a6
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>
#include <functional>
#include <chrono>
#include <iomanip>
#include <sstream>
#include <iterator>
using Z=std::int64_t;
using L=__int128_t;
using U=__uint128_t;
using std::array;
using std::vector;
constexpr Z S=Z(1)<<36, INF=Z(1)<<60;
void require(bool b,const char* m){
    if(!b)throw std::runtime_error(m);
}
Z checked(L a){
    if(a < -L(INF)*4 || a > L(INF)*4) throw std::runtime_error("fixed-point range exceeded");
    return Z(a);
}
Z fl(L n,L d){
    require(d>0,"nonpositive divisor");
    L q=n/d,r=n%d;
    return checked(q-(r<0));
}
Z ce(L n,L d){
    require(d>0,"nonpositive divisor");
    L q=n/d,r=n%d;
    return checked(q+(r>0));
}
Z mulup(Z a,Z b){
    return ce(L(a)*b,S);
}
Z divup(Z a,Z b){
    return ce(L(a)*S,b);
}
struct I{
    Z l,u;
    I():l(0),u(0){
    }
    I(int a):l(Z(a)*S),u(l){
    }
    static I raw(Z a,Z b){
        require(a<=b,"empty interval");
        require(a>=-INF*4&&b<=INF*4,"interval endpoint range");
        I x;
        x.l=a;
        x.u=b;
        return x;
    }
    static I pt(Z x){
        return raw(x,x);
    }
};
I Q(Z a,Z b){
    return I::raw(fl(L(a)*S,b),ce(L(a)*S,b));
}
I operator+(I a,I b){
    return I::raw(checked(L(a.l)+b.l),checked(L(a.u)+b.u));
}
I operator-(I a){
    return I::raw(-a.u,-a.l);
}
I operator-(I a,I b){
    return a+(-b);
}
I operator*(I a,int n){
    return n>=0?I::raw(checked(L(a.l)*n),checked(L(a.u)*n)):I::raw(checked(L(a.u)*n),checked(L(a.l)*n));
}
I operator*(int n,I a){
    return a*n;
}
I operator/(I a,int n){
    require(n>0,"integer division");
    return I::raw(fl(a.l,n),ce(a.u,n));
}
I operator*(I a,I b){
    L p[]={
        L(a.l)*b.l,L(a.l)*b.u,L(a.u)*b.l,L(a.u)*b.u};
    auto mm=std::minmax_element(p,p+4);
    return I::raw(fl(*mm.first,S),ce(*mm.second,S));
}
I operator/(I a,I b){
    require(b.l>0,"interval division by nonpositive interval");
    if(a.l>=0)return I::raw(fl(L(a.l)*S,b.u),ce(L(a.u)*S,b.l));
    if(a.u<=0)return -((-a)/b);
    return I::raw(fl(L(a.l)*S,b.l),ce(L(a.u)*S,b.l));
}
I sq(I a){
    if(a.l>=0)return I::raw(fl(L(a.l)*a.l,S),ce(L(a.u)*a.u,S));
    if(a.u<=0)return sq(-a);
    return I::raw(0,ce(std::max(L(a.l)*a.l,L(a.u)*a.u),S));
}
I pos(I a){
    return I::raw(std::max(Z(0),a.l),std::max(Z(0),a.u));
}
I mi(I a,I b){
    return I::raw(std::min(a.l,b.l),std::min(a.u,b.u));
}
I ma(I a,I b){
    return I::raw(std::max(a.l,b.l),std::max(a.u,b.u));
}
I hull(I a,I b){
    return I::raw(std::min(a.l,b.l),std::max(a.u,b.u));
}
// The floating-point square root is only an initial guess; integer inequalities
// determine and check the actual result, including on platforms with poor libm.
Z isqrt(U n){
    long double seed=std::sqrt((long double)n);
    require(std::isfinite(seed)&&seed>=0&&seed<(long double)(Z(1)<<60),"sqrt seed");
    Z q=Z(seed);
    while(U(q)*q>n)--q;
    while(U(q+1)*(q+1)<=n)++q;
    require(U(q)*q<=n&&U(q+1)*(q+1)>n,"sqrt bracketing");
    return q;
}
I root(I a){
    require(a.l>=0,"negative sqrt");
    Z l=isqrt(U(a.l)*S),u=isqrt(U(a.u)*S);
    return I::raw(l,u+(U(u)*u<U(a.u)*S));
}
I PI, D, CHI;
array<I,1025> AT;
I series(I t){
    require(t.l>=0&&t.u<=S/2+2,"atan series domain");
    I t2=sq(t),p=t,r;
    for(int k=0;k<24;k++){
        I s=p/(2*k+1);
        r=k%2?r-s:r+s;
        p=p*t2;
    }
    return I::raw(r.l,(r+p/49).u);
}
I atan_slow(I t){
    if(t.u<=S/2)return series(t);
    require(t.l>=0&&t.u<=S,"atan table domain");
    return PI/4-series((I(1)-t)/(I(1)+t));
}
void init_atan(){
    PI=series(Q(1,5))*16-series(Q(1,239))*4;
    D=PI*7/24;
    require(D.l>Q(9,10).u&&D.u<S,"density bracket");
    for(int j=0;j<=1024;j++)AT[j]=atan_slow(Q(j,1024));
}
I atan_pt(Z x){
    require(x>=0&&x<=S,"atan point domain");
    int j=int(L(x)*1024/S);
    if(j==1024)return AT[j];
    I t=Q(j,1024),v=I::pt(x),z=(v-t)/(I(1)+v*t);
    z=pos(z);
    I low=z-z*sq(z)/3;
    I up=low+z*sq(sq(z))/5;
    return AT[j]+I::raw(low.l,up.u);
}
I atan01(I t){
    require(t.l>=0&&t.u<=S,"atan interval domain");
    return I::raw(atan_pt(t.l).l,atan_pt(t.u).u);
}
I argpt(Z x,Z y){
    require(y>=0,"arg domain");
    if(x==0){
        require(y>0,"undefined angle");
        return PI/2;
    }
    if(y==0)return x>0?I(0):PI;
    Z a=std::abs(x);
    I z=y<=a?atan01(I::pt(y)/I::pt(a)):PI/2-atan01(I::pt(a)/I::pt(y));
    return x>0?z:PI-z;
}
// Argument in upper half-plane: decreasing in x, increasing in y if x>0.
I arg(I x,I y){
    require(y.l>0,"arg positive height required");
    I lo=argpt(x.u,x.u>=0?y.l:y.u),hi=argpt(x.l,x.l>=0?y.u:y.l);
    return I::raw(lo.l,hi.u);
}
I acospt(Z x){
    require(-S<=x&&x<=S,"acos point domain");
    if(x==S)return I(0);
    if(x==-S)return PI;
    if(x==0)return PI/2;
    I y=root(pos(I(1)-sq(I::pt(x))));
    I lo=argpt(x,x>0?y.l:y.u),hi=argpt(x,x>0?y.u:y.l);
    return I::raw(lo.l,hi.u);
}
I acosI(I x){
    Z l=std::max(-S,x.l),u=std::min(S,x.u);
    require(l<=u,"acos inconsistent enclosure");
    return I::raw(acospt(u).l,acospt(l).u);
}
int pidx(int i,int j){
    if(i>j)std::swap(i,j);
    return i==0?j:i==1?j+2:5;
}
int enc(std::initializer_list<int> a){
    int n=0;
    for(int v:a){
        require(v>=0&&v<3,"bad digit");
        n=3*n+v;
    }
    return n;
}
array<int,8> digits8(int n){
    array<int,8>d;
    for(int z=7;z>=0;--z){
        d[z]=n%3;
        n/=3;
    }
    return d;
}
int G[41][24],V[3][6],W[6561];
constexpr int C0[3][6]={
    {
        520,520,520,870,960,1130}
    ,{
        335,335,335,720,760,960}
    ,{
        250,250,250,580,630,840}
};
constexpr int CC[3][6]={
    {
        8678,8678,8678,6448,5735,4266}
    ,{
        9444,9444,9444,7518,7248,5735}
    ,{
        9689,9689,9689,8364,8080,6674}
};
constexpr int LM[3][6]={
    {
        25,25,25,12,7,7}
    ,{
        25,25,25,10,0,6}
    ,{
        25,25,25,5,0,6}
};
constexpr int VV[3][6]={
    {
        538,-1232,-1852,-1530,-4971,-8942}
    ,{
        2589,949,4256,2166,298,-5222}
    ,{
        -653,715,475,5114,2611,4627}
};
constexpr int TB[3][6]={
    {
        1047197,1230959,1318116,1459455,1570796,1696124}
    ,{
        679673,841068,927295,1047197,1159279,1287002}
    ,{
        505360,643501,722734,823033,927295,1047197}
};
I TH[3][3][3];
I ca(int i,int j,int k){
    return Q(C0[i][pidx(j,k)],1000);
}
int chi_coeff(int i,int j,int k){
    return i==1?(pidx(j,k)==2?1:pidx(j,k)==5?-2:0):0;
}
void read_data(std::istream& a,std::istream& b){
    auto read=[](std::istream& f){
        long long x;
        require(bool(f>>x)&&x>=-1000000&&x<=1000000,"bad/missing integer");
        return int(x);
    };
    for(int m=0;m<=40;m++){
        require(read(a)==5*m,"knot index");
        for(int c=0;c<24;c++){
            G[m][c]=read(a);
            require(G[m][c]>=0&&((m&&!(m<=12&&c>=18))||G[m][c]==0),"profile sign or zero condition");
        }
    }
    for(int i=0;i<3;i++)for(int j=0;j<6;j++){
        V[i][j]=read(b);
        require(V[i][j]==VV[i][j],"corner shares differ from manuscript");
    }
    for(int &x:W)x=read(b);
    std::string extra;
    require(!(a>>extra)&&!(b>>extra),"surplus input data");
    for(int t=0;t<6561;t++){
        auto [i,j,k,l,a,b,c,d]=digits8(t);
        require(W[t]==W[enc({i,j,l,k,b,a,d,c})]&&W[t]==-W[enc({j,i,k,l,c,d,a,b})],"transfer symmetry");
    }
    std::cout<<"PASS integer input and all transfer symmetries\n";
}
I tight(int i,int j,int k){
    return D*root(I((i+1)*(j+1)*(k+1)*(i+j+k+3)))-(TH[i][j][k]*((i+1)*(i+1))+TH[j][i][k]*((j+1)*(j+1))+TH[k][i][j]*((k+1)*(k+1)))/2;
}
void init_tight(){
    for(int i=0;i<3;i++)for(int j=0;j<3;j++)for(int k=0;k<3;k++)TH[i][j][k]=acosI(I(1)-Q(2*(j+1)*(k+1),(i+j+2)*(i+k+2)));
    CHI=argpt(3*S,4*S)*5/2-PI*3/4;
    require(CHI.u<0,"chi sign");
}
I area2(array<I,3>x){
    return pos(x[0]+x[1]+x[2])*pos(-x[0]+x[1]+x[2])*pos(x[0]-x[1]+x[2])*pos(x[0]+x[1]-x[2])/16;
}
I excess(array<int,3>r,array<I,3>x){
    I A=root(area2(x));
    require(A.l>0,"excess degenerate");
    I z;
    for(int j=0;j<3;j++)z=z+arg(sq(x[j])+sq(x[(j+2)%3])-sq(x[(j+1)%3]),A*4)*((r[j]+1)*(r[j]+1));
    return D*A-z/2;
}
I E0[3][3][3];
void check_local(){
    Z minm=INF;
    for(int i=0;i<3;i++)for(int j=0;j<3;j++)for(int k=0;k<3;k++){
        E0[i][j][k]=tight(i,j,k);
        require(TH[i][j][k].l>=Q(TB[i][pidx(j,k)],1000000).u&&TH[i][j][k].u<=Q(TB[i][pidx(j,k)]+1,1000000).l,"tight angle bracket");
    }
    for(int i=0;i<3;i++)for(int j=i;j<3;j++)for(int k=j;k<3;k++){
        int v=V[i][pidx(j,k)]+V[j][pidx(i,k)]+V[k][pidx(i,j)],cc=chi_coeff(i,j,k)+chi_coeff(j,i,k)+chi_coeff(k,i,j);
        if(i==0&&j==1&&k==2){
            require(v==0&&cc==1,"123 symbolic balance");
        }
        else if(i==1&&j==2&&k==2){
            require(v==0&&cc==-2,"233 symbolic balance");
        }
        else{
            require(cc==0,"exceptional chi");
            I m=E0[i][j][k]-Q(v,100000)-Q(1,10000);
            require(m.l>0,"corner inequality");
            minm=std::min(minm,m.l);
        }
    }
    std::cout<<"PASS corner shares; minimum exceptional slack >= "<<minm<<"/"<<S<<"\n";
    minm=INF;
    int cnt=0;
    for(int i=0;i<3;i++)for(int j=i;j<3;j++)for(int k=0;k<3;k++)for(int m=1;m<=12;m++){
        array<I,3>x={
            I(i+j+2)+Q(m,20),I(j+k+2),I(k+i+2)};
        I margin=excess({i,j,k},x)-E0[i][j][k]-Q(G[m][3*pidx(i,j)+k],100000);
        require(margin.l>0,"small-gap axis comparison");
        minm=std::min(minm,margin.l);
        cnt++;
    }
    std::cout<<"PASS "<<cnt<<" small-gap knots; minimum slack >= "<<minm<<"/"<<S<<"\n";
}
// Exact polynomial checks for analytic near-contact reduction. D=dd/10.
using Poly=array<Z,5>;
Poly add(Poly a,Poly b){
    for(int i=0;i<5;i++)a[i]=checked(L(a[i])+b[i]);
    return a;
}
Poly scale(Poly a,Z c){
    for(Z&x:a)x=checked(L(x)*c);
    return a;
}
Poly prod(Poly a,Poly b){
    Poly c{
    };
    for(int i=0;i<5;i++)for(int j=0;j<5;j++){
        if(i+j>=5){
            require(!a[i]||!b[j],"polynomial degree overflow");
            continue;
        }
        c[i+j]=checked(L(c[i+j])+L(a[i])*b[j]);
    }
    return c;
}
void check_derivatives(){
    for(int i=1;i<=3;i++)for(int j=1;j<=3;j++)for(int k=1;k<=3;k++)for(int dd:{9,10}){
        int X=(i+j)*(i+j),Y=(j+k)*(j+k),Z0=(i+k)*(i+k);
        for(int m:{0,3}){
            I z=sq(I(i+k)+Q(m,5));
            I v=Q(dd,10)*z*(I(X+Y)-z)+I((k*k-i*i)*(X-Y))+z*(i*i+k*k-2*j*j);
            require(v.l>0,"mixed derivative endpoint");
        }
        Poly xp{
            X,1}
        , yp{
            Y+Z0-X,-1};
        Poly N=add(add(scale(prod(xp,yp),dd),scale(xp,10*(i*i+j*j-2*k*k))),Poly{10*(i*i-j*j)*(Y-Z0)});
        Poly NX=add(Poly{dd*(Y+Z0)+10*(i*i+j*j-2*k*k)},scale(xp,-2*dd));
        Poly H=add(Poly{4*Y*Z0},scale(prod(yp,yp),-1));
        Poly B=add(prod(H,add(scale(prod(xp,NX),2),scale(N,-1))),scale(prod(prod(N,xp),yp),-2));
        require(B[4]==dd&&B[0]<0&&B[1]<0&&B[2]+640<0&&B[2]+640+8*B[3]<0,"axis concavity polynomial");
    }
    std::cout<<"PASS analytic small-gap derivative coefficients\n";
}
// Angle lower bounds: reproduce the Bernstein proof, with independent dyadic arithmetic.
I cos_lower(I x){
    I p(1),s(1),x2=sq(x);
    for(int m=1;m<=5;m++){
        p=p*x2/((2*m-1)*2*m);
        s=m%2?s-p:s+p;
    }
    return s;
}
I Gpoly(I X,I Y,I Z0,int a,int b,int c){
    I p=I(a+b)-X,q=I(a+c)-Z0,t=I(b+c)-Y;
    return I(4*a*b*c)+p*q*t-sq(t)*a-sq(q)*b-sq(p)*c;
}
void check_angles(){
    for(int i=0;i<3;i++)for(int j=0;j<3;j++)for(int k=0;k<3;k++){
        int pa=pidx(j,k),x=i+j+2,y=j+k+2,z=k+i+2,a=(i+2)*(i+2),b=(j+2)*(j+2),c=(k+2)*(k+2);
        I C=Q(CC[i][pa],10000),lam=Q(LM[i][pa],100);
        require(cos_lower(ca(i,j,k)).l>=C.u,"cos lower constant");
        require((I(x*x+z*z-y*y)-C*(2*x*z)).u<=0,"tight angle test");
        auto corner=[&](int x0,int x1,int z0,int z1,int Y){
            for(int s:{x0,x1})for(int t:{z0,z1})require((I(s*s+t*t-Y)-C*(2*s*t)).u<=0,"large opposite edge angle test");
        };
        corner(x,x+2,z,z+2,y*y+7);
        int u=x,v=z;
        if(i==0&&j==2&&k==2){
            corner(4,5,4,6,36);
            corner(4,6,4,5,36);
            u=v=5;
        }
        I bb[27];
        int lo[]={
            u*u,y*y,v*v}
        ,hi[]={
            (x+2)*(x+2),y*y+7,(z+2)*(z+2)};
        for(int p=0;p<3;p++)for(int q=0;q<3;q++)for(int r=0;r<3;r++){
            I X=Q((2-p)*lo[0]+p*hi[0],2),Y=Q((2-q)*lo[1]+q*hi[1],2),Z0=Q((2-r)*lo[2]+r*hi[2],2);
            bb[9*p+3*q+r]=sq(C)*X*Z0*4-sq(X+Z0-Y)-lam*Gpoly(X,Y,Z0,a,b,c);
        }
        for(int stride:{9,3,1})for(int q=0;q<27;q++)if((q/stride)%3==1)bb[q]=bb[q]*2-(bb[q-stride]+bb[q+stride])/2;
        for(I z0:bb)require(z0.l>0,"Bernstein coefficient");
    }
    std::cout<<"PASS all 729 Bernstein coefficients and angle endpoint tests\n";
}
// Geometry: dyadic cubes, safe infeasibility tests, rigorous profile hulls.
I profilept(int col,Z h){
    require(h>=0&&h<=2*S,"profile domain");
    int m=int(L(h)*20/S);
    if(m==40)return Q(G[40][col],100000);
    I t=I::pt(h)*20-I(m);
    return Q(G[m][col],100000)+Q(G[m+1][col]-G[m][col],100000)*t;
}
I profile(int col,I h){
    I r=hull(profilept(col,h.l),profilept(col,h.u));
    int a=int(ce(L(h.l)*20,S)),b=int(fl(L(h.u)*20,S));
    for(int m=a;m<=b;m++)r=hull(r,Q(G[m][col],100000));
    return r;
}
struct Geo{
    array<int,3>r;
    long long visits=0,excluded=0,accepted=0,small=0;
    int maxdepth=0;
    Z minslack=INF;
    bool test(array<I,3>h){
        // true means accepted or impossible
        // opposite gaps ordered for equal radii: opposite i is side jk.
        if((r[0]==r[1]&&h[1].l>h[2].u)||(r[1]==r[2]&&h[2].l>h[0].u)){
            excluded++;
            return true;
        }
        if(std::max({h[0].u,h[1].u,h[2].u})<=Q(3,5).l){
            small++;
            return true;
        }
        array<I,3>x,X;
        for(int j=0;j<3;j++){
            x[j]=I(r[j]+r[(j+1)%3]+2)+h[j];
            X[j]=sq(x[j]);
        }
        I a2=area2(x),A=root(a2);
        array<I,3>H;
        for(int t=0;t<3;t++){
            int i=r[t]+1,j=r[(t+1)%3]+1,k=r[(t+2)%3]+1,g=i+j+2,a=(i+1)*(i+1),b=(j+1)*(j+1),c=(k+1)*(k+1);
            I xx=X[t],yy=X[(t+1)%3],zz=X[(t+2)%3];
            I U0=(I(g*g)-xx)*(xx-I((i-j)*(i-j)))/(xx*4);
            if(U0.u<0){
                excluded++;
                return true;
            }
            U0=pos(U0);
            I T=x[t]*(yy+zz-xx+I(a+b-2*c)-(zz-yy)*((i-j)*g)/xx);
            if(sq(T).l>(a2*U0*64).u){
                excluded++;
                return true;
            }
            I cap=root(U0);
            H[t]=I::raw(-cap.u,cap.u);
            if(A.l>0){
                I tH=T/(A*8);
                Z lo=std::max(H[t].l,tH.l),hi=std::min(H[t].u,tH.u);
                if(lo>hi){
                    excluded++;
                    return true;
                }
                H[t]=I::raw(lo,hi);
            }
        }
        if(A.l<=0)return false;
        I phi;
        for(int t=0;t<3;t++){
            int p=pidx(r[t],r[(t+1)%3]);
            phi=phi+profile(3*p+r[(t+2)%3],h[t])+profile(18+p,h[t])*H[t];
        }
        int mn=(r[0]+1)*(r[0]+1);
        I E=D*A-PI*mn/2;
        for(int t=0;t<3;t++){
            int w=(r[t]+1)*(r[t]+1)-mn;
            if(w)E=E-arg(X[t]+X[(t+2)%3]-X[(t+1)%3],A*4)*w/2;
        }
        Z gap=(E-E0[r[0]][r[1]][r[2]]-phi).l;
        if(gap>=0){
            accepted++;
            minslack=std::min(minslack,gap);
            return true;
        }
        return false;
    }
    void walk(array<I,3>h,int depth){
        visits++;
        maxdepth=std::max(maxdepth,depth);
        if(test(h))return;
        int j=0;
        for(int k=1;k<3;k++)if(h[k].u-h[k].l>h[j].u-h[j].l)j=k;
        if(depth>=75||h[j].u-h[j].l<=1){
            std::cerr<<"unresolved geometry "<<r[0]+1<<r[1]+1<<r[2]+1<<" at depth "<<depth<<" gaps ";
            for(auto a:h)std::cerr<<double(a.l)/S<<":"<<double(a.u)/S<<" ";
            std::cerr<<"\n";
            throw std::runtime_error("geometry unresolved");
        }
        Z mid=(h[j].l+h[j].u)/2;
        auto q=h;
        q[j].u=mid;
        walk(q,depth+1);
        q=h;
        q[j].l=mid;
        walk(q,depth+1);
    }
};
void geometry(int typ=0){
    for(int i=0;i<3;i++)for(int j=i;j<3;j++)for(int k=j;k<3;k++){
        if(typ&&typ!=100*(i+1)+10*(j+1)+k+1)continue;
        Geo g{
            {
                i,j,k}
        };
        I h=I::raw(0,2*S);
        g.walk({h,h,h},0);
        std::cout<<"PASS geometry "<<i+1<<j+1<<k+1<<": nodes="<<g.visits<<" depth="<<g.maxdepth<<" excluded="<<g.excluded<<" accepted="<<g.accepted<<" small="<<g.small<<"\n";
    }
}
// Closed-walk certificates. In the zero-defect regime use exact units 10^-5
// (rounding each arc independently could destroy zero cycles).
struct Arc{
    int s,t;
    Z w;
};
void potentials(const vector<Arc>& arcs){
    array<Z,243>rho{
    };
    for(int p=0;p<243;p++){
        bool change=false;
        for(auto a:arcs){
            Z v=checked(L(rho[a.s])+a.w);
            if(v<rho[a.t]){
                rho[a.t]=v;
                change=true;
            }
        }
        if(!change)break;
    }
    for(auto a:arcs)require(L(rho[a.t])<=L(rho[a.s])+a.w,"closed-walk potential failed");
}
constexpr int NA=-999999;
constexpr int REPL[3][6]={
    {
        538,NA,NA,NA,-4971,NA}
    ,{
        NA,NA,1645,2166,NA,0}
    ,{
        NA,3326,NA,NA,0,4627}
};
void check_cycles(){
    // First prove the near-zero pair-count restrictions.
    // 6283183.9 and 6283186.1 are conservative bounds for 10^6(2pi +- 10^-7).
    require((PI*2-Q(1,10000000)).l>Q(62831839,10000000).u && (PI*2+Q(1,10000000)).u<Q(62831861,10000000).l,"near-zero defect enclosure");
    int nmax[3]={
        6,9,12};
    for(int i=0;i<3;i++){
        require(10LL*(nmax[i]+1)*(*std::min_element(TB[i],TB[i]+6))>62831861,"pair-count total bound");
        array<int,6>m{
        };
        std::function<void(int,int)> rec=[&](int j,int left){
            if(j==6){
                int n=std::accumulate(m.begin(),m.end(),0),b=0;
                for(int t=0;t<6;t++)b+=m[t]*TB[i][t];
                if(10LL*b>62831861||10LL*(b+n)<62831839)return;
                for(int t=0;t<6;t++)require(!m[t]||REPL[i][t]!=NA,"near-zero pair restriction");
                if(i==1)require(m[2]==2*m[5],"near-zero radius2 relation");
                if(i==2)require(m[1]==m[4],"near-zero radius3 relation");
                int original=0,replaced=0;
                for(int t=0;t<6;t++)if(m[t]){
                    original+=m[t]*V[i][t];
                    replaced+=m[t]*REPL[i][t];
                }
                require(original==replaced&&(! (i==1) || m[2]-2*m[5]==0),"near-zero share replacement");
                return;
            }
            for(int t=0;t<=left;t++){
                m[j]=t;
                rec(j+1,left-t);
            }
        };
        rec(0,nmax[i]);
    }
    for(int kind=0;kind<5;kind++){
        int i=kind<3?kind:kind-2;
        vector<Arc>arcs;
        for(int code=0;code<2187;code++){
            auto [unused,j,k,l,a,b,c,d]=digits8(code);
            (void)unused;
            int p=pidx(j,l);
            Z w=W[enc({i,j,k,l,a,b,c,d})];
            if(kind<3){
                if(REPL[i][pidx(a,k)]==NA||REPL[i][pidx(k,j)]==NA||REPL[i][p]==NA||REPL[i][pidx(l,b)]==NA)continue;
                w+=REPL[i][p];
            }
            else{
                w=(Q(w+V[i][p],100000)+CHI*chi_coeff(i,j,l)+TH[i][j][l]*Q(i==1?56:51,1000)).l;
            }
            arcs.push_back({enc({a,k,j,l,c}),enc({k,j,l,b,d}),w});
        }
        potentials(arcs);
        std::cout<<"PASS "<<(kind<3?"near-zero":"large-negative")<<" graph radius "<<i+1<<" arcs="<<arcs.size()<<"\n";
    }
}
// Exact min-plus products: matrix entries are integers in units 10^-5.
constexpr int BIG=1000000000;
struct Mat{
    int a[3][3];
    static Mat id(){
        Mat t;
        for(int i=0;i<3;i++)for(int j=0;j<3;j++)t.a[i][j]=i==j?0:BIG;
        return t;
    }
};
Mat minprod(const Mat&a,const Mat&b){
    Mat c;
    for(int i=0;i<3;i++)for(int j=0;j<3;j++){
        c.a[i][j]=BIG;
        for(int k=0;k<3;k++)if(a.a[i][k]<BIG&&b.a[k][j]<BIG)c.a[i][j]=std::min(c.a[i][j],a.a[i][k]+b.a[k][j]);
    }
    return c;
}
struct Pair{
    Z ell,ratio;
};
using Pairs=vector<Pair>;
// Coordinatewise dominated records can never maximize any later charge bound.
void insert(Pairs&p,Pair q){
    for(auto t:p)if(t.ell>=q.ell&&t.ratio>=q.ratio)return;
    for(size_t i=0;i<p.size();){
        if(p[i].ell<=q.ell&&p[i].ratio<=q.ratio){
            p[i]=p.back();
            p.pop_back();
        }
        else i++;
    }
    p.push_back(q);
}
vector<Pairs> EN(6561*81),EP(6561*81),OP(729*81);
struct FanScan{
    int i;
    vector<int>w;
    long long words=0,negative=0,zero=0,positive=0,nontrivial=0,marks=0;
    int K()const{
        return i==1?7:4;
    }
    bool canonical(){
        int n=int(w.size());
        for(int k=1;k<n;k++){
            for(int j=0;j<n;j++){
                if(w[(j+k)%n]<w[j])return false;
                if(w[(j+k)%n]>w[j])break;
            }
        }
        return true;
    }
    void emit(Z tl,Z tu){
        int n=int(w.size());
        words++;
        I defect=PI*2-I::raw(tl,tu);
        int sign=defect.l>0?1:defect.u<0?-1:0;
        if(sign<0)negative++;
        else if(sign>0)positive++;
        else zero++;
        // Compute all costs with exact integer matrix arithmetic and keep chi symbolic.
        Mat m[25];
        int s=0;
        auto at=[&](int z){
            return w[(z+2*n)%n];
        };
        for(int z=0;z<n;z++){
            int j=at(z),k=at(z-1),l=at(z+1),a=at(z-2),b=at(z+2);
            s+=chi_coeff(i,j,l);
            int v=V[i][pidx(j,l)];
            int o=enc({i,j,k,l,a,b,0,0});
            for(int c=0;c<3;c++)for(int d=0;d<3;d++)m[z].a[c][d]=v+W[o+3*c+d];
        }
        Z ch=(CHI*s).l;
        Mat all=Mat::id();
        for(int z=0;z<n;z++)all=minprod(all,m[z]);
        int low=std::min({all.a[0][0],all.a[1][1],all.a[2][2]});
        if(checked(L(fl(L(low)*S,100000))+ch)>=0)return;
        // Zero-defect fans must have nonnegative balance. A near-zero graph
        // covers any such fan even if independent interval endpoints overlap.
        if(defect.l>=-Q(1,10000000).l&&defect.u<=Q(1,10000000).l)return;
        require(sign!=0,"unresolved zero defect with negative lower balance");
        Z dist=sign>0?defect.l:-defect.u;
        require(dist>0,"nonpositive defect distance");
        nontrivial++;
        for(int z=0;z<n;z++){
            int j=at(z),k=at(z-1),l=at(z+1),a=at(z-2),b=at(z+2),wa=at(z-3),wb=at(z+3);
            bool endpoint=sign<0||(i==2&&j==0&&(k==2||l==2));
            bool opposite=sign>0;
            if(!endpoint&&!opposite)continue;
            Mat path=Mat::id();
            for(int t=2;t<=n-2;t++)path=minprod(path,m[(z+t)%n]);
            for(int e=0;e<3;e++)for(int c=0;c<3;c++)for(int d=0;d<3;d++)for(int f=0;f<3;f++){
                if(path.a[f][e]>=BIG)continue;
                int value=m[(z+n-1)%n].a[e][c]+m[z].a[c][d]+m[(z+1)%n].a[d][f]+path.a[f][e];
                Z balance=checked(L(fl(L(value)*S,100000))+ch);
                if(balance>=0)continue;
                Pair p{
                    -balance,divup(-balance,dist)};
                marks++;
                if(endpoint){
                    int ctx=enc({i,j,k,l,a,b,c,d}),lab=(3*wa+e)*9+3*wb+f;
                    insert((sign<0?EN:EP)[81*ctx+lab],p);
                }
                if(opposite){
                    int ctx=enc({i,k,j,l,b,d}),lab=(3*c+a)*9+3*f+wb;
                    insert(OP[81*ctx+lab],p);
                }
            }
        }
    }
    void rec(int cl,Z tl,Z tu){
        int n=int(w.size());
        if(n>=3){
            int j=w.back(),k=w.front();
            int cl1=cl+C0[i][pidx(j,k)];
            Z tl1=tl+TH[i][j][k].l,tu1=tu+TH[i][j][k].u;
            if(L(cl1)*S<=L((PI*2).u)*1000&&(!i||tl1<=(PI*2+I(K())).u)&&canonical())emit(tl1,tu1);
        }
        if(n==25)return;
        int last=w.back();
        for(int j=w.front();j<3;j++){
            int c=cl+C0[i][pidx(last,j)];
            Z lo=tl+TH[i][last][j].l,hi=tu+TH[i][last][j].u;
            if(L(c)*S>L((PI*2).u)*1000||(i&&lo>(PI*2+I(K())).u))continue;
            w.push_back(j);
            rec(c,lo,hi);
            w.pop_back();
        }
    }
    void run(){
        for(int j=0;j<3;j++){
            w={
                j};
            rec(0,0,0);
        }
        std::cout<<"PASS fan enumeration radius "<<i+1<<": words="<<words<<" negative="<<negative<<" zero="<<zero<<" positive="<<positive<<" potentially negative balances="<<nontrivial<<" marked bounds="<<marks<<"\n";
    }
};
// For R-, R+, O respectively, compute interval enclosures of the one-gap
// response at a point. The real response is nonnegative and nondecreasing.
I response(int kind,int i,int j,int k,I h){
    if(h.u==0)return I(0);
    if(kind==1){
        if(!(i==2&&j==0&&k==2))return I(0);
        h=mi(h,root(I(20))-I(4));
    }
    I x=I(i+j+2)+h,y(j+k+2),z(k+i+2);
    if(kind==2){
        I u=acosI((sq(y)+sq(z)-sq(x))/(y*z*2));
        return pos(mi(u,PI-ca(i,j,k)-ca(j,i,k))-TH[k][i][j]);
    }
    I t=acosI((sq(x)+sq(z)-sq(y))/(x*z*2));
    return kind==0?pos(TH[i][j][k]-ma(t,ca(i,j,k))):pos(t-TH[i][j][k]);
}
// Upper bound of response(h)/h throughout the exact real interval [a,b].
Z resp_ratio(int kind,int i,int j,int k,I a,I b){
    if(kind==1&&!(i==2&&j==0&&k==2))return 0;
    I va=response(kind,i,j,k,a),vb=response(kind,i,j,k,b);
    Z best=INF;
    if(a.l>0)best=divup(vb.u,a.l);
    // The derivative of a capped positive part is bounded by the positive
    // part of the uncapped derivative; breakpoints do not invalidate this.
    I x=I(i+j+2)+hull(a,b),y(j+k+2),z(k+i+2);
    I A=root(area2({x,y,z}));
    if(A.l>0){
        I der=kind==2?x/(A*2):(sq(x)+sq(y)-sq(z))/(x*A*4);
        if(kind==1)der=-der;
        Z slope=std::max(Z(0),der.u);
        if(a.u==0)best=std::min(best,slope);
        else if(a.l>0){
            I end=(I::pt(va.u)+(b-a)*I::pt(slope))/b;
            Z bd=std::max(divup(va.u,a.l),end.u);
            best=std::min(best,bd);
        }
    }
    require(best<INF,"no finite response/h bound");
    return best;
}
Z endpoint_ratio(int sign,int i,int j,int k,int l,I a,I b){
    return checked(L(resp_ratio(sign,i,j,k,a,b))+resp_ratio(sign,i,j,l,a,b));
}
Z charge(const Pairs&ps,Z g,Z a){
    Z mx=0;
    for(auto p:ps){
        Z v=mulup(p.ratio,g);
        if(a>0)v=std::min(v,divup(p.ell,a));
        mx=std::max(mx,v);
    }
    return mx;
}
Z large_ratio(int i){
    return i? (Q(i==1?56:51,1000)*(I(1)+PI*2/(i==1?7:4))).u:0;
}
struct EdgeScan{
    int i,j,k,l;
    long long intervals=0,checks=0,joint=0;
    int maxdepth=0;
    Z minmargin=INF;
    void test(int m,int a0,int b0,int den,int depth,const vector<int>&ctxs){
        intervals++;
        maxdepth=std::max(maxdepth,depth);
        I a=Q(m*den+a0,20*den),b=Q(m*den+b0,20*den);
        int col=3*pidx(i,j);
        I fl0=Q(G[m][col+k]+G[m][col+l],100000),fl1=Q(G[m+1][col+k]+G[m+1][col+l],100000);
        auto f=[&](int n){
            return fl0+(fl1-fl0)*Q(n,den);
        };
        Z cap=(f(b0)/b).l;
        if(a.l>0)cap=std::min(cap,(f(a0)/a).l);
        else{
            require(m==0&&a0==0,"unexpected zero interval endpoint");
            cap=(fl1*20).l;
        }
        Z gi0=endpoint_ratio(0,i,j,k,l,a,b),gi1=endpoint_ratio(1,i,j,k,l,a,b),gj0=endpoint_ratio(0,j,i,k,l,a,b),gj1=endpoint_ratio(1,j,i,k,l,a,b),gk=resp_ratio(2,i,j,k,a,b),gl=resp_ratio(2,i,j,l,a,b);
        Z bigi=mulup(large_ratio(i),gi0),bigj=mulup(large_ratio(j),gj0);
        vector<int>bad;
        for(int ct:ctxs){
            int aa=ct/27,bb=ct/9%3,cc=ct/3%3,dd=ct%3;
            int ti=enc({i,j,k,l,aa,bb,cc,dd}),tj=enc({j,i,k,l,cc,dd,aa,bb}),tk=enc({k,aa,i,j,cc,l}),tl=enc({l,bb,i,j,dd,k});
            array<Z,81>p,q,r,s;
            Z mp=0,mq=0,mr=0,ms=0;
            for(int z=0;z<81;z++){
                p[z]=std::max({bigi,charge(EN[ti*81+z],gi0,a.l),charge(EP[ti*81+z],gi1,a.l)});
                q[z]=std::max({bigj,charge(EN[tj*81+z],gj0,a.l),charge(EP[tj*81+z],gj1,a.l)});
                r[z]=charge(OP[tk*81+z],gk,a.l);
                s[z]=charge(OP[tl*81+z],gl,a.l);
                mp=std::max(mp,p[z]);
                mq=std::max(mq,q[z]);
                mr=std::max(mr,r[z]);
                ms=std::max(ms,s[z]);
            }
            checks++;
            Z bound=checked(L(mp)+mq+mr+ms);
            if(L(cap)-bound<Q(1,10000).u){
                joint++;
                bound=0;
                for(int A=0;A<9;A++)for(int D0=0;D0<9;D0++){
                    Z left=0,right=0;
                    for(int B=0;B<9;B++)left=std::max(left,checked(L(p[9*A+B])+s[9*B+D0]));
                    for(int C=0;C<9;C++)right=std::max(right,checked(L(q[9*C+D0])+r[9*A+C]));
                    bound=std::max(bound,checked(L(left)+right));
                }
            }
            Z margin=checked(L(cap)-bound);
            if(margin>=Q(1,10000).u)minmargin=std::min(minmargin,margin);
            else bad.push_back(ct);
        }
        if(bad.empty())return;
        if(depth>=18){
            std::cerr<<"unresolved capacity: "<<i+1<<j+1<<k+1<<l+1<<" context "<<bad.front()<<" h in ["<<double(a.l)/S<<","<<double(b.u)/S<<"]\n";
            throw std::runtime_error("capacity unresolved");
        }
        test(m,2*a0,a0+b0,2*den,depth+1,bad);
        test(m,a0+b0,2*b0,2*den,depth+1,bad);
    }
};
void fans(){
    for(int i=0;i<3;i++){
        FanScan f{
        };
        f.i=i;
        f.run();
    }
    long long nr=0,pr=0,orr=0;
    for(auto&p:EN)nr+=p.size();
    for(auto&p:EP)pr+=p.size();
    for(auto&p:OP)orr+=p.size();
    std::cout<<"Pareto records EN="<<nr<<" EP="<<pr<<" OP="<<orr<<"\n";
    vector<int>ctx(81);
    std::iota(ctx.begin(),ctx.end(),0);
    long long intervals=0,checks=0,joint=0;
    int depth=0;
    Z margin=INF;
    for(int i=0;i<3;i++)for(int j=0;j<3;j++)for(int k=0;k<3;k++)for(int l=0;l<3;l++){
        EdgeScan e{
            i,j,k,l};
        for(int m=0;m<40;m++)e.test(m,0,1,1,0,ctx);
        intervals+=e.intervals;
        checks+=e.checks;
        joint+=e.joint;
        depth=std::max(depth,e.maxdepth);
        margin=std::min(margin,e.minmargin);
        std::cout<<"PASS edge group "<<i+1<<j+1<<k+1<<l+1<<" intervals="<<e.intervals<<" checks="<<e.checks<<" depth="<<e.maxdepth<<"\n";
    }
    std::cout<<"PASS all compatible fans: intervals="<<intervals<<" comparisons="<<checks<<" joint="<<joint<<" depth="<<depth<<" min capacity minus demand per gap >= "<<margin<<"/"<<S<<"\n";
}
// Check the illustrative obstruction to independent maximization in the paper.
void check_example() {
    auto balance_defect=[](const std::string& w0,const std::string& u0) {
        int n=int(w0.size()),num=0;
        I d=PI*2;
        auto w=[&](int z){
            return w0[(z+2*n)%n]-'1';
        };
        auto u=[&](int z){
            return u0[(z+2*n)%n]-'1';
        };
        for(int z=0;z<n;z++) {
            num+=V[0][pidx(w(z),w(z+1))]+W[enc({0,w(z),w(z-1),w(z+1),w(z-2),w(z+2),u(z-1),u(z)})];
            d=d-TH[0][w(z)][w(z+1)];
        }
        int cl=0;
        for(int z=0;z<n;z++)cl+=C0[0][pidx(w(z),w(z+1))];
        require(Q(cl,1000).u<=(PI*2).l,"example fan admissibility");
        return std::pair<int,I>{
            num,d};
    };
    auto [b1,d1]=balance_defect("11331","31113");
    auto [b2,d2]=balance_defect("1133","1212");
    require(b1==-11070&&b2==-12590&&d1.u<0&&d2.l>0,"example balances and signs");
    I h=Q(1,10), l1=Q(-b1,100000),l2=Q(-b2,100000);
    I g1=response(0,0,0,0,h)*2,g2=response(2,0,0,0,h);
    I total=(mi(l1,l1*g1/(-d1))+mi(l2,l2*g2/d2))*2;
    require(total.l>Q(10602,100000).u,"example independent demand");
    require(2*G[2][0]-1==10087,"example exact edge capacity");
    // Their shared label A is (3,1) at the endpoint and (2,3) at the opposite.
    // Check the compatible maximum using the independently generated envelope.
    Z g0=endpoint_ratio(0,0,0,0,0,h,h),go=resp_ratio(2,0,0,0,h,h);
    int ti=enc({0,0,0,0,2,2,2,2}),tk=enc({0,2,0,0,2,0});
    array<Z,81> p,r;
    for(int z=0;z<81;z++){
        p[z]=charge(EN[81*ti+z],g0,h.l);
        r[z]=charge(OP[81*tk+z],go,h.l);
    }
    Z bound=0;
    for(int A=0;A<9;A++)for(int D0=0;D0<9;D0++) {
        Z a=0,b=0;
        for(int B=0;B<9;B++)a=std::max(a,checked(L(p[9*A+B])+r[9*B+D0]));
        for(int C=0;C<9;C++)b=std::max(b,checked(L(p[9*C+D0])+r[9*A+C]));
        bound=std::max(bound,checked(L(a)+b));
    }
    require((I::pt(bound)*h).u<Q(10074,100000).u,"example compatible bound");
    std::cout<<"PASS illustrative independent-versus-compatible fan comparison\n";
}
// Remaining finite comparisons in the rigidity argument.
void check_incidence() {
    constexpr int lo[3][2]={
        {
            31404,0}
        ,{
            18540,25734}
        ,{
            12845,18525}
    };
    constexpr int hi[3][2]={
        {
            31425,0}
        ,{
            18553,25746}
        ,{
            12895,18570}
    };
    const int j[3][2]={
        {
            2,0}
        ,{
            1,3}
        ,{
            1,2}
    }
    , k[3][2]={
        {
            3,0}
        ,{
            3,3}
        ,{
            2,3}
    };
    I tau=Q(1,1000);
    require((PI*40000).l>I(125663).u && (PI*40000).u<I(125664).l,"full turn in incidence units");
    for(int i=1;i<=3;i++) {
        for(int t=0;t<2;t++) {
            if(i==1&&t==1)continue;
            int jj=j[i-1][t],kk=k[i-1][t],x=i+jj,y=jj+kk,z=i+kk;
            int den=2*x*z,num=x*x+z*z-y*y;
            require(den*x-num*z>=0&&den*z-num*x>=0,"incidence adjacent linear terms");
            I q=Q(num,den);
            I cl=q-(tau*(2*y)+sq(tau))/den;
            I cu=q+((I(1)-q)*(2*(x+z))*tau+sq(tau)*4)/den;
            I ang=acosI(I::raw(cl.l,cu.u));
            require(ang.l>=Q(lo[i-1][t],20000).u&&ang.u<=Q(hi[i-1][t],20000).l,"near-contact angle enclosure");
        }
        int minlo=i==1?lo[0][0]:std::min(lo[i-1][0],lo[i-1][1]);
        require(11*minlo>125664,"incidence degree bound");
        int count=0;
        for(int a=0;a<=10;a++)for(int b=0;b<=10-a;b++) {
            if(i==1&&b)continue;
            int lower=a*lo[i-1][0]+b*lo[i-1][1],upper=a*hi[i-1][0]+b*hi[i-1][1];
            if(lower>125663||upper<125664)continue;
            require(a==4&&b==2*(i-1),"incidence count restriction");
            ++count;
        }
        require(count==1,"incidence enumeration count");
    }
    require((PI*(Q(205,3)+Q(7*1024,72))).u<I(1000).l,"converse-deficit coefficient");
    std::cout<<"PASS near-contact angle bounds, incidence counts and converse coefficient\n";
}
// Exact integer checks for the short list of distances in the bond-turn proof.
// u=(7+24i)/25, v=(-7+24i)/25.  For j<=5 all integer intermediates fit int64.
void check_turns() {
    auto dist_num=[](int j,int k){
        Z a=1,b=0,p=1;
        for(int z=0;z<j;z++){
            int c=z<k?7:-7;
            Z na=c*a-24*b,nb=24*a+c*b;
            a=na;
            b=nb;
            p*=25;
        }
        return std::pair<Z,Z>{
            50*(p-a),p};
    };
    auto dcheck=[&](int j,int k,Z n,Z d){
        auto [a,b]=dist_num(j,k);
        require(L(a)*d==L(b)*n,"bond-turn distance");
    };
    dcheck(4,1,196,25);
    dcheck(4,3,196,25);
    dcheck(4,2,0,1);
    dcheck(3,0,7744,625);
    dcheck(5,5,224676,390625);
    dcheck(5,4,7744,625);
    std::cout<<"PASS bond-turn rational distances\n";
}
// Original public certificate, geometry.txt; see the manuscript for its SHA-256.
static const char GEOMETRY_DATA[]=R"DISKDATA(0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
5 2579 2970 3077 3239 3857 4119 3582 4320 4678 4280 5214 5704 4892 6006 6642 5705 7036 7848 0 0 0 0 0 0
10 5044 5866 6099 6352 7634 8181 7040 8566 9309 8395 10316 11321 9606 11890 13189 11209 13932 15586 0 0 0 0 0 0
15 7389 8686 9064 9333 11330 12184 10368 12736 13888 12339 15303 16848 14136 17651 19640 16504 20685 23210 0 0 0 0 0 0
20 9611 11428 11970 12177 14942 16125 13558 16826 18414 16107 20174 22286 18476 23286 25994 21587 27294 30721 0 0 0 0 0 0
25 11704 14090 14817 14877 18465 20004 16604 20832 22882 19694 24926 27632 22620 28792 32248 26450 33755 38115 0 0 0 0 0 0
30 13662 16669 17602 17427 21898 23816 19500 24750 27291 23093 29557 32884 26562 34166 38401 31087 40066 45392 0 0 0 0 0 0
35 15481 19163 20324 19822 25236 27561 22237 28577 31637 26298 34064 38041 30295 39407 44452 35491 46224 52550 0 0 0 0 0 0
40 17153 21570 22982 22053 28478 31236 24808 32309 35918 29302 38444 43102 33812 44510 50398 39655 52228 59588 0 0 0 0 0 0
45 18673 23886 25573 24114 31621 34839 27206 35942 40130 32099 42696 48065 37105 49475 56238 43571 58073 66503 0 0 0 0 0 0
50 20033 26109 28096 25998 34660 38367 29422 39473 44273 34680 46816 52928 40167 54297 61969 47230 63758 73295 0 0 0 0 0 0
55 20578 27372 29613 26847 36442 40539 30485 41585 46861 35904 49245 55922 41671 57167 65522 49074 67158 77512 0 0 0 0 0 0
60 20823 28327 30821 27329 37828 42298 31142 43253 48982 36655 51148 58353 42641 59434 68419 50300 69853 80958 0 0 0 0 0 0
65 20913 29814 32053 27512 38290 40649 31649 42779 47331 36557 49355 53022 42471 55195 61259 48986 62693 71642 1442 1193 1519 1355 2576 0
70 21003 31302 33286 27695 38752 39001 32155 42304 45681 36459 47561 47691 42301 50957 54099 47672 55532 62325 2884 2385 3039 2710 5151 0
75 21092 32789 34518 27878 39214 37352 32662 41830 44030 36361 45768 42360 42130 46718 46939 46358 48372 53009 4325 3578 4558 4065 7727 0
80 21182 34276 35750 28061 39676 35704 32825 41355 42379 36263 43974 37029 41960 42480 39779 45045 41211 43693 5767 4771 6078 5419 10302 0
85 21272 35656 36983 28245 40138 34055 32980 40881 40729 36165 42181 31698 41790 38241 32619 43731 34051 34377 7209 5963 7597 6774 12878 0
90 21362 36408 37529 28428 40600 32406 33136 40406 39078 36067 40387 26367 41620 34003 25459 42417 26890 25060 8651 7156 9117 8129 15453 0
95 21452 37161 38076 28611 41062 30758 33291 39932 37427 35969 38594 21036 41450 29764 18299 41103 19730 15744 10093 8348 10636 9484 18029 0
100 21738 37913 38622 28794 41524 30758 33446 39932 37273 35969 38594 21036 41450 29764 18299 41103 19730 15744 11535 9541 12156 10839 20604 0
105 22023 38665 39169 28977 41986 30758 33602 39932 37118 35969 38594 21036 41450 29764 18299 41103 19730 15744 12976 11421 13861 12920 23180 0
110 22309 39417 39715 29160 42448 30758 33757 39932 36963 35969 38594 21036 41450 29764 18299 41103 19730 15744 14418 13301 15566 15001 25755 0
115 22595 40170 40262 29343 42910 30758 33912 39932 36808 35969 38594 21036 41450 29764 18299 41103 19730 15744 15860 15181 17272 17082 28331 0
120 22881 40922 40808 29526 43372 30758 34068 39932 36653 35969 38594 21036 41450 29764 18299 41103 19730 15744 17302 17061 18977 19163 30907 3311
125 23167 41674 41355 29709 43834 30758 34223 39932 36499 35969 38594 21036 41450 29764 18299 41103 19730 15744 18744 18941 20682 21244 33482 6622
130 23453 42427 41901 29892 44296 30758 34378 39932 36344 35969 38594 21036 41558 29764 18299 41103 19730 15744 20185 20821 22388 23325 36058 9933
135 23739 43179 42448 30076 44758 30758 34534 39932 36189 35969 38594 21036 41810 29764 18299 41103 19730 15744 21627 22701 24093 25406 38633 13244
140 24024 43931 42994 30259 45220 30758 34689 39932 36034 35969 38594 21036 42425 29764 18299 41103 19730 15744 23069 24581 25798 27487 41209 16555
145 24310 44684 43541 30442 45652 30758 34844 39932 35879 35969 38594 21036 43039 29764 18299 41103 19730 15744 24511 26461 27504 29568 42003 19866
150 24596 45236 43541 30625 46084 30758 35000 39932 35724 35969 38594 21036 43587 29764 18299 41103 19730 15744 24511 28341 29209 31649 42736 23177
155 24643 45236 43541 30808 46517 30758 35155 39932 35570 36049 38594 21036 43805 29764 18299 41103 19730 15744 24511 30221 30914 33730 42736 26489
160 24644 45237 43541 30991 46517 30758 35310 39932 35415 36129 38594 21036 43923 29764 18299 41103 19730 15744 24511 30221 32460 35421 42736 29800
165 24644 45237 43541 31047 46517 30758 35465 39932 35260 36208 38594 21036 44041 29764 18299 41103 19730 15744 24511 30221 32460 36585 42736 33111
170 24644 45238 43541 31104 46517 30758 35530 39932 35244 36288 38594 21036 44158 29764 18299 41234 19730 15744 24511 30221 32460 36585 42736 36422
175 24644 45238 43541 31160 46517 30758 35594 39932 35228 36368 38594 21036 44233 29764 18299 41366 19730 15744 24511 30221 32460 36585 42736 38038
180 24645 45239 43541 31216 46517 30758 35658 39932 35212 36448 38594 21036 44233 29764 18299 41497 19730 15744 24511 30221 32460 36585 42736 38038
185 24645 45239 43541 31273 46517 30758 35722 39932 35196 36528 38594 21036 44233 29764 18299 41628 19730 15744 24511 30221 32460 36585 42736 38038
190 24645 45240 43541 31329 46517 30758 35786 39932 35180 36608 38594 21036 44234 29764 18299 41759 19730 15744 24511 30221 32460 36585 42736 38038
195 24645 45240 43541 31385 46517 30758 35850 39932 35164 36688 38594 21036 44234 29764 18299 41890 19730 15744 24511 30221 32460 36585 42736 38038
200 24646 45241 43541 31441 46517 30758 35914 39932 35148 36768 38594 21036 44234 29764 18299 42022 19730 15744 24511 30221 32460 36585 42736 38038
)DISKDATA";

// Original public certificate, fees.txt; see the manuscript for its SHA-256.
static const char FEES_DATA[]=R"DISKDATA(538 -1232 -1852 -1530 -4971 -8942
2589 949 4256 2166 298 -5222
-653 715 475 5114 2611 4627
0 3147 2962 3147 550 -538 2962 -538 550
-3147 0 -185 0 -2597 -3725 -185 -3725 -2597
-2962 185 0 185 -2412 -5889 0 -3540 -2412
-3147 0 -185 0 -2597 -3725 -185 -3725 -2597
-550 2597 2412 2597 0 -1128 2412 -1128 -5561
538 3725 5889 3725 1128 0 3540 0 2346
-2962 185 0 185 -2412 -3540 0 -5889 -2412
538 3725 3540 3725 1128 0 5889 0 2346
-550 2597 2412 2597 5561 -2346 2412 -2346 0
0 -1372 -5208 -1372 -3076 8 -2595 -1372 -1055
1372 0 -2480 0 -413 1380 -325 0 317
5208 2480 0 3432 3884 5407 4498 4026 6473
1372 0 -3432 0 -315 1380 -325 0 317
3076 413 -3884 315 0 1695 -10 315 632
-8 -1380 -5407 -1380 -1695 0 -1705 -1380 -1063
2595 325 -4498 325 10 1705 0 325 641
1372 0 -4026 0 -315 1380 -325 0 317
1055 -317 -6473 -317 -632 1063 -641 -317 0
0 -3035 -700 0 798 188 -403 0 25
3035 0 2918 1077 1874 1265 -927 1077 1102
700 -2918 0 1735 1735 888 -611 700 725
0 -1077 -1735 0 798 188 -1311 0 25
-798 -1874 -1735 -798 0 -609 -2108 -798 -772
-188 -1265 -888 -188 609 0 -1499 -188 -163
403 927 611 1311 2108 1499 0 1311 1363
0 -1077 -700 0 798 188 -1311 0 25
-25 -1102 -725 -25 772 163 -1363 -25 0
0 -1372 -2595 -1372 -3076 -1372 -5208 8 -1055
1372 0 -325 0 -315 0 -3432 1380 317
2595 325 0 325 10 325 -4498 1705 641
1372 0 -325 0 -413 0 -2480 1380 317
3076 315 -10 413 0 315 -3884 1695 632
1372 0 -325 0 -315 0 -4026 1380 317
5208 3432 4498 2480 3884 4026 0 5407 6473
-8 -1380 -1705 -1380 -1695 -1380 -5407 0 -1063
1055 -317 -641 -317 -632 -317 -6473 1063 0
0 -1104 -458 -1104 -458 -458 -458 -458 -458
1104 0 419 0 419 419 419 419 419
458 -419 0 -419 0 0 0 0 0
1104 0 419 0 419 419 419 419 419
458 -419 0 -419 0 0 0 0 0
458 -419 0 -419 0 0 0 0 0
458 -419 0 -419 0 0 0 0 0
458 -419 0 -419 0 0 0 0 0
458 -419 0 -419 0 0 0 0 0
0 646 646 646 646 646 646 646 646
-646 0 0 0 0 0 0 0 0
-646 0 0 0 0 0 0 0 0
-646 0 0 0 0 0 0 0 0
-646 0 0 0 0 0 0 0 0
-646 0 0 0 0 0 0 0 0
-646 0 0 0 0 0 0 0 0
-646 0 0 0 0 0 0 0 0
-646 0 0 0 0 0 0 0 0
0 0 -403 -3035 798 0 -700 188 25
0 0 -1311 -1077 798 0 -1735 188 25
403 1311 0 927 2108 1311 611 1499 1363
3035 1077 -927 0 1874 1077 2918 1265 1102
-798 -798 -2108 -1874 0 -798 -1735 -609 -772
0 0 -1311 -1077 798 0 -700 188 25
700 1735 -611 -2918 1735 700 0 888 725
-188 -188 -1499 -1265 609 -188 -888 0 -163
-25 -25 -1363 -1102 772 -25 -725 163 0
0 646 646 646 646 646 646 646 646
-646 0 0 0 0 0 0 0 0
-646 0 0 0 0 0 0 0 0
-646 0 0 0 0 0 0 0 0
-646 0 0 0 0 0 0 0 0
-646 0 0 0 0 0 0 0 0
-646 0 0 0 0 0 0 0 0
-646 0 0 0 0 0 0 0 0
-646 0 0 0 0 0 0 0 0
0 2186 2186 2186 2186 2186 2186 2186 2186
-2186 0 0 0 0 0 0 0 -33
-2186 0 0 0 0 0 0 0 0
-2186 0 0 0 0 0 0 0 -33
-2186 0 0 0 0 0 0 0 0
-2186 0 0 0 0 0 0 0 0
-2186 0 0 0 0 0 0 0 0
-2186 0 0 0 0 0 0 0 0
-2186 33 0 33 0 0 0 0 0
-3325 -3971 -183 -3971 -183 -183 -183 -183 167
-2311 -2957 831 -2957 831 831 831 831 1182
-2111 -2757 1031 -2757 1031 1031 1031 1031 1382
-2311 -2957 831 -2957 831 831 831 831 1182
-3142 -3788 0 -3788 0 0 0 0 351
-3144 -3790 -2 -3790 -2 -2 -2 -2 348
-2111 -2757 1031 -2757 1031 1031 1031 1031 1382
-3144 -3790 -2 -3790 -2 -2 -2 -2 348
-3325 -3971 -183 -3971 -183 -183 -183 -183 167
-3311 -787 -787 -647 -787 -787 3650 -3119 -787
-2023 501 501 641 501 501 4938 -1831 501
-2664 -141 -141 0 -141 -141 4297 -2472 -141
-1338 1185 1185 1325 1185 1185 5622 -1147 1185
-2523 0 0 140 0 0 4437 -2332 0
-2523 0 0 140 0 0 4437 -2332 0
-2414 109 109 250 109 109 4547 -2222 109
-2523 0 0 140 0 0 4437 -2332 0
-2523 0 0 140 0 0 4437 -2332 0
6579 4605 4605 7051 4605 4605 4605 4605 4605
1974 0 0 2446 0 0 0 0 0
1974 0 0 2446 0 0 0 0 0
1974 0 0 2446 0 0 0 0 0
1974 0 0 2446 0 0 0 0 0
1357 -617 -617 1829 -617 -617 -617 -617 -617
1974 0 0 2446 0 0 0 0 0
1974 0 0 2446 0 0 0 0 0
1974 0 0 2446 0 0 0 0 0
-3311 -647 3650 -787 -787 -3119 -787 -787 -787
-1338 1325 5622 1185 1185 -1147 1185 1185 1185
-2414 250 4547 109 109 -2222 109 109 109
-2023 641 4938 501 501 -1831 501 501 501
-2523 140 4437 0 0 -2332 0 0 0
-2523 140 4437 0 0 -2332 0 0 0
-2664 0 4297 -141 -141 -2472 -141 -141 -141
-2523 140 4437 0 0 -2332 0 0 0
-2523 140 4437 0 0 -2332 0 0 0
1292 -3458 1292 -3458 3362 1292 1292 1292 1292
-497 -5247 -497 -5247 1574 -497 -497 -497 -497
0 -4750 0 -4750 2070 0 0 0 0
-497 -5247 -497 -5247 1574 -497 -497 -497 -497
0 -4750 0 -4750 2070 0 0 0 0
0 -4750 0 -4750 2070 0 0 0 0
0 -4750 0 -4750 2070 0 0 0 0
0 -4750 0 -4750 2070 0 0 0 0
0 -4750 0 -4750 2070 0 0 0 0
-940 -1487 -965 -1288 -1288 -1235 -1035 -1288 -1085
348 -200 323 0 0 53 252 0 203
348 -200 323 0 0 53 252 0 203
348 -200 323 0 0 53 252 0 203
348 -200 323 0 0 53 252 0 203
348 -200 323 0 0 53 252 0 203
348 -200 323 0 0 53 252 0 203
348 -200 323 0 0 53 252 0 203
6848 6300 6823 6500 6500 6553 6752 6500 6703
6579 7051 4605 4605 4605 4605 4605 4605 4605
1974 2446 0 0 0 0 0 0 0
1974 2446 0 0 0 0 0 0 0
1974 2446 0 0 0 0 0 0 0
1974 2446 0 0 0 0 0 0 0
1974 2446 0 0 0 0 0 0 0
1974 2446 0 0 0 0 0 0 0
1357 1829 -617 -617 -617 -617 -617 -617 -617
1974 2446 0 0 0 0 0 0 0
-940 -1288 -1035 -1487 -1288 -1288 -965 -1235 -1085
348 0 252 -200 0 0 323 53 203
348 0 252 -200 0 0 323 53 203
348 0 252 -200 0 0 323 53 203
348 0 252 -200 0 0 323 53 203
348 0 252 -200 0 0 323 53 203
348 0 252 -200 0 0 323 53 203
348 0 252 -200 0 0 323 53 203
6848 6500 6752 6300 6500 6500 6823 6553 6703
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
-3250 -3250 -3250 -3250 -3250 -3250 -3250 -3250 -3250
0 0 0 0 0 0 0 0 0
3442 3443 3442 3443 3443 3443 3442 3443 3442
-2570 -2570 -2570 -2570 -2570 -2570 -2570 -2570 -2570
-3250 -3250 -3250 -3250 -3250 -3250 -3250 -3250 -3250
-2570 -2570 -2570 -2570 -2570 -2570 -2570 -2570 -2570
-6500 -6500 -6500 -6500 -6500 -6500 -6500 -6500 -6500
1016 -317 0 -317 0 0 0 0 193
1877 544 861 544 861 861 861 861 1054
1877 544 861 544 861 861 861 861 1054
1877 544 861 544 861 861 861 861 1054
1016 -317 0 -317 0 0 0 0 193
1016 -317 0 -317 0 0 0 0 193
1877 544 861 544 861 861 861 861 1054
1016 -317 0 -317 0 0 0 0 193
371 -961 -644 -961 -644 -644 -644 -644 -451
-5435 125 -2641 125 125 125 -2531 125 -1283
-8347 -2787 -5553 -2787 -2787 -2787 -5444 -2787 -4195
-6421 -861 -3627 -861 -861 -861 -3517 -861 -2269
-5560 0 -2766 0 0 0 -2657 0 -1408
-7361 -1801 -4567 -1801 -1801 -1801 -4457 -1801 -3209
-5560 0 -2766 0 0 0 -2657 0 -1408
-5560 0 -2766 0 0 0 -2657 0 -1408
-7396 -1836 -4602 -1836 -1836 -1836 -4492 -1836 -3243
-5604 -44 -2810 -44 -44 -44 -2700 -44 -1452
861 861 861 861 861 861 1708 1708 1708
0 0 0 0 0 0 847 847 847
0 0 0 0 0 0 847 847 847
0 0 0 0 0 0 847 847 847
422 422 422 422 422 422 1269 1269 1269
0 0 0 0 0 0 847 847 847
0 0 0 0 0 0 847 847 847
0 0 0 0 0 0 847 847 847
422 422 422 422 422 422 1269 1269 1269
-5435 125 -2531 125 125 125 -2641 125 -1283
-5560 0 -2657 0 0 0 -2766 0 -1408
-5560 0 -2657 0 0 0 -2766 0 -1408
-8347 -2787 -5444 -2787 -2787 -2787 -5553 -2787 -4195
-7361 -1801 -4457 -1801 -1801 -1801 -4567 -1801 -3209
-7396 -1836 -4492 -1836 -1836 -1836 -4602 -1836 -3243
-6421 -861 -3517 -861 -861 -861 -3627 -861 -2269
-5560 0 -2657 0 0 0 -2766 0 -1408
-5604 -44 -2700 -44 -44 -44 -2810 -44 -1452
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
6500 6500 6500 6500 6500 6500 6500 6500 6500
109 109 109 109 109 109 109 109 109
-313 -313 -313 -313 -313 -313 -313 -313 -313
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
2465 2465 2465 2465 2465 2465 2465 2465 2465
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
-422 -422 -422 -422 -422 -422 -422 -422 -422
0 0 0 0 0 0 0 0 0
861 861 1708 861 861 1708 861 861 1708
0 0 847 0 0 847 0 0 847
0 0 847 0 0 847 0 0 847
0 0 847 0 0 847 0 0 847
422 422 1269 422 422 1269 422 422 1269
0 0 847 0 0 847 0 0 847
0 0 847 0 0 847 0 0 847
0 0 847 0 0 847 0 0 847
422 422 1269 422 422 1269 422 422 1269
109 109 109 109 109 109 109 109 109
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
-313 -313 -313 -313 -313 -313 -313 -313 -313
2465 2465 2465 2465 2465 2465 2465 2465 2465
-422 -422 -422 -422 -422 -422 -422 -422 -422
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
293 293 293 293 293 293 293 293 293
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
-86 -86 -86 -86 -86 -86 -86 -86 -86
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
3325 2311 2111 2311 3142 3144 2111 3144 3325
3971 2957 2757 2957 3788 3790 2757 3790 3971
183 -831 -1031 -831 0 2 -1031 2 183
3971 2957 2757 2957 3788 3790 2757 3790 3971
183 -831 -1031 -831 0 2 -1031 2 183
183 -831 -1031 -831 0 2 -1031 2 183
183 -831 -1031 -831 0 2 -1031 2 183
183 -831 -1031 -831 0 2 -1031 2 183
-167 -1182 -1382 -1182 -351 -348 -1382 -348 -167
3311 2023 2664 1338 2523 2523 2414 2523 2523
787 -501 141 -1185 0 0 -109 0 0
787 -501 141 -1185 0 0 -109 0 0
647 -641 0 -1325 -140 -140 -250 -140 -140
787 -501 141 -1185 0 0 -109 0 0
787 -501 141 -1185 0 0 -109 0 0
-3650 -4938 -4297 -5622 -4437 -4437 -4547 -4437 -4437
3119 1831 2472 1147 2332 2332 2222 2332 2332
787 -501 141 -1185 0 0 -109 0 0
-6579 -1974 -1974 -1974 -1974 -1357 -1974 -1974 -1974
-4605 0 0 0 0 617 0 0 0
-4605 0 0 0 0 617 0 0 0
-7051 -2446 -2446 -2446 -2446 -1829 -2446 -2446 -2446
-4605 0 0 0 0 617 0 0 0
-4605 0 0 0 0 617 0 0 0
-4605 0 0 0 0 617 0 0 0
-4605 0 0 0 0 617 0 0 0
-4605 0 0 0 0 617 0 0 0
3311 1338 2414 2023 2523 2523 2664 2523 2523
647 -1325 -250 -641 -140 -140 0 -140 -140
-3650 -5622 -4547 -4938 -4437 -4437 -4297 -4437 -4437
787 -1185 -109 -501 0 0 141 0 0
787 -1185 -109 -501 0 0 141 0 0
3119 1147 2222 1831 2332 2332 2472 2332 2332
787 -1185 -109 -501 0 0 141 0 0
787 -1185 -109 -501 0 0 141 0 0
787 -1185 -109 -501 0 0 141 0 0
-1292 497 0 497 0 0 0 0 0
3458 5247 4750 5247 4750 4750 4750 4750 4750
-1292 497 0 497 0 0 0 0 0
3458 5247 4750 5247 4750 4750 4750 4750 4750
-3362 -1574 -2070 -1574 -2070 -2070 -2070 -2070 -2070
-1292 497 0 497 0 0 0 0 0
-1292 497 0 497 0 0 0 0 0
-1292 497 0 497 0 0 0 0 0
-1292 497 0 497 0 0 0 0 0
940 -348 -348 -348 -348 -348 -348 -348 -6848
1487 200 200 200 200 200 200 200 -6300
965 -323 -323 -323 -323 -323 -323 -323 -6823
1288 0 0 0 0 0 0 0 -6500
1288 0 0 0 0 0 0 0 -6500
1235 -53 -53 -53 -53 -53 -53 -53 -6553
1035 -252 -252 -252 -252 -252 -252 -252 -6752
1288 0 0 0 0 0 0 0 -6500
1085 -203 -203 -203 -203 -203 -203 -203 -6703
-6579 -1974 -1974 -1974 -1974 -1974 -1974 -1357 -1974
-7051 -2446 -2446 -2446 -2446 -2446 -2446 -1829 -2446
-4605 0 0 0 0 0 0 617 0
-4605 0 0 0 0 0 0 617 0
-4605 0 0 0 0 0 0 617 0
-4605 0 0 0 0 0 0 617 0
-4605 0 0 0 0 0 0 617 0
-4605 0 0 0 0 0 0 617 0
-4605 0 0 0 0 0 0 617 0
940 -348 -348 -348 -348 -348 -348 -348 -6848
1288 0 0 0 0 0 0 0 -6500
1035 -252 -252 -252 -252 -252 -252 -252 -6752
1487 200 200 200 200 200 200 200 -6300
1288 0 0 0 0 0 0 0 -6500
1288 0 0 0 0 0 0 0 -6500
965 -323 -323 -323 -323 -323 -323 -323 -6823
1235 -53 -53 -53 -53 -53 -53 -53 -6553
1085 -203 -203 -203 -203 -203 -203 -203 -6703
0 0 3250 0 -3442 2570 3250 2570 6500
0 0 3250 0 -3443 2570 3250 2570 6500
0 0 3250 0 -3442 2570 3250 2570 6500
0 0 3250 0 -3443 2570 3250 2570 6500
0 0 3250 0 -3443 2570 3250 2570 6500
0 0 3250 0 -3443 2570 3250 2570 6500
0 0 3250 0 -3442 2570 3250 2570 6500
0 0 3250 0 -3443 2570 3250 2570 6500
0 0 3250 0 -3442 2570 3250 2570 6500
0 1288 1797 1288 0 -641 1797 -641 0
-1288 0 509 0 -1288 -1929 509 -1929 -1288
-1797 -509 0 -509 -1797 -2438 0 -2438 -1797
-1288 0 509 0 -1288 -1929 509 -1929 -1288
0 1288 1797 1288 0 -641 1797 -641 0
641 1929 2438 1929 641 0 2438 0 641
-1797 -509 0 -509 -1797 -2438 0 -2438 -1797
641 1929 2438 1929 641 0 2438 0 641
0 1288 1797 1288 0 -641 1797 -641 0
0 -485 0 0 0 0 247 0 0
485 0 485 485 485 485 732 485 485
0 -485 0 0 0 0 247 0 0
0 -485 0 0 0 0 247 0 0
0 -485 0 0 0 0 247 0 0
0 -485 0 0 0 0 247 0 0
-247 -732 -247 -247 -247 -247 0 -247 -247
0 -485 0 0 0 0 247 0 0
0 -485 0 0 0 0 247 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 247 -485 0 0 0 0 0
0 0 247 -485 0 0 0 0 0
-247 -247 0 -732 -247 -247 -247 -247 -247
485 485 732 0 485 485 485 485 485
0 0 247 -485 0 0 0 0 0
0 0 247 -485 0 0 0 0 0
0 0 247 -485 0 0 0 0 0
0 0 247 -485 0 0 0 0 0
0 0 247 -485 0 0 0 0 0
0 2170 2170 2170 2166 2170 2170 2170 2170
-2170 0 0 0 0 0 0 0 0
-2170 0 0 0 0 0 0 0 0
-2170 0 0 0 0 0 0 0 0
-2166 0 0 0 0 0 0 0 0
-2170 0 0 0 0 0 0 0 0
-2170 0 0 0 0 0 0 0 0
-2170 0 0 0 0 0 0 0 0
-2170 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
-1361 1401 -4611 1401 0 0 -4611 0 1380
-4139 -1377 -7389 -1377 -2778 -2778 -7389 -2778 -1398
-1252 1511 -4502 1511 109 109 -4502 109 1489
-4139 -1377 -7389 -1377 -2778 -2778 -7389 -2778 -1398
-1361 1401 -4611 1401 0 0 -4611 0 1380
-3153 -390 -6403 -390 -1792 -1792 -6403 -1792 -412
-1252 1511 -4502 1511 109 109 -4502 109 1489
-3153 -390 -6403 -390 -1792 -1792 -6403 -1792 -412
-1208 1554 -4458 1554 152 153 -4458 153 1533
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
-1295 0 0 0 0 0 -4971 0 0
-1295 0 0 0 0 0 -4971 0 0
-1295 0 0 0 0 0 -4971 0 0
-2398 -1103 -1103 -1103 -1103 -1103 -6074 -1103 -1103
-1423 -128 -128 -128 -128 -128 -5100 -128 -128
-1571 -275 -275 -275 -275 -275 -5247 -275 -275
-1219 77 77 77 76 77 -4895 77 77
-1295 0 0 0 0 0 -4971 0 0
-1219 77 77 77 76 77 -4895 77 77
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
-1295 0 -4971 0 0 0 0 0 0
-2398 -1103 -6074 -1103 -1103 -1103 -1103 -1103 -1103
-1219 77 -4895 77 76 77 77 77 77
-1295 0 -4971 0 0 0 0 0 0
-1423 -128 -5100 -128 -128 -128 -128 -128 -128
-1295 0 -4971 0 0 0 0 0 0
-1295 0 -4971 0 0 0 0 0 0
-1571 -275 -5247 -275 -275 -275 -275 -275 -275
-1219 77 -4895 77 76 77 77 77 77
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
-1016 -1877 -1877 -1877 -1016 -1016 -1877 -1016 -371
317 -544 -544 -544 317 317 -544 317 961
0 -861 -861 -861 0 0 -861 0 644
317 -544 -544 -544 317 317 -544 317 961
0 -861 -861 -861 0 0 -861 0 644
0 -861 -861 -861 0 0 -861 0 644
0 -861 -861 -861 0 0 -861 0 644
0 -861 -861 -861 0 0 -861 0 644
-193 -1054 -1054 -1054 -193 -193 -1054 -193 451
5435 8347 6421 5560 7361 5560 5560 7396 5604
-125 2787 861 0 1801 0 0 1836 44
2641 5553 3627 2766 4567 2766 2766 4602 2810
-125 2787 861 0 1801 0 0 1836 44
-125 2787 861 0 1801 0 0 1836 44
-125 2787 861 0 1801 0 0 1836 44
2531 5444 3517 2657 4457 2657 2657 4492 2700
-125 2787 861 0 1801 0 0 1836 44
1283 4195 2269 1408 3209 1408 1408 3243 1452
-861 0 0 0 -422 0 0 0 -422
-861 0 0 0 -422 0 0 0 -422
-861 0 0 0 -422 0 0 0 -422
-861 0 0 0 -422 0 0 0 -422
-861 0 0 0 -422 0 0 0 -422
-861 0 0 0 -422 0 0 0 -422
-1708 -847 -847 -847 -1269 -847 -847 -847 -1269
-1708 -847 -847 -847 -1269 -847 -847 -847 -1269
-1708 -847 -847 -847 -1269 -847 -847 -847 -1269
5435 5560 5560 8347 7361 7396 6421 5560 5604
-125 0 0 2787 1801 1836 861 0 44
2531 2657 2657 5444 4457 4492 3517 2657 2700
-125 0 0 2787 1801 1836 861 0 44
-125 0 0 2787 1801 1836 861 0 44
-125 0 0 2787 1801 1836 861 0 44
2641 2766 2766 5553 4567 4602 3627 2766 2810
-125 0 0 2787 1801 1836 861 0 44
1283 1408 1408 4195 3209 3243 2269 1408 1452
0 0 0 0 0 0 0 0 -6500
0 0 0 0 0 0 0 0 -6500
0 0 0 0 0 0 0 0 -6500
0 0 0 0 0 0 0 0 -6500
0 0 0 0 0 0 0 0 -6500
0 0 0 0 0 0 0 0 -6500
0 0 0 0 0 0 0 0 -6500
0 0 0 0 0 0 0 0 -6500
0 0 0 0 0 0 0 0 -6500
-109 313 0 0 -2465 0 0 422 0
-109 313 0 0 -2465 0 0 422 0
-109 313 0 0 -2465 0 0 422 0
-109 313 0 0 -2465 0 0 422 0
-109 313 0 0 -2465 0 0 422 0
-109 313 0 0 -2465 0 0 422 0
-109 313 0 0 -2465 0 0 422 0
-109 313 0 0 -2465 0 0 422 0
-109 313 0 0 -2465 0 0 422 0
-861 0 0 0 -422 0 0 0 -422
-861 0 0 0 -422 0 0 0 -422
-1708 -847 -847 -847 -1269 -847 -847 -847 -1269
-861 0 0 0 -422 0 0 0 -422
-861 0 0 0 -422 0 0 0 -422
-1708 -847 -847 -847 -1269 -847 -847 -847 -1269
-861 0 0 0 -422 0 0 0 -422
-861 0 0 0 -422 0 0 0 -422
-1708 -847 -847 -847 -1269 -847 -847 -847 -1269
-109 0 0 313 -2465 422 0 0 0
-109 0 0 313 -2465 422 0 0 0
-109 0 0 313 -2465 422 0 0 0
-109 0 0 313 -2465 422 0 0 0
-109 0 0 313 -2465 422 0 0 0
-109 0 0 313 -2465 422 0 0 0
-109 0 0 313 -2465 422 0 0 0
-109 0 0 313 -2465 422 0 0 0
-109 0 0 313 -2465 422 0 0 0
-293 0 0 0 86 0 0 0 0
-293 0 0 0 86 0 0 0 0
-293 0 0 0 86 0 0 0 0
-293 0 0 0 86 0 0 0 0
-293 0 0 0 86 0 0 0 0
-293 0 0 0 86 0 0 0 0
-293 0 0 0 86 0 0 0 0
-293 0 0 0 86 0 0 0 0
-293 0 0 0 86 0 0 0 0
1361 4139 1252 4139 1361 3153 1252 3153 1208
-1401 1377 -1511 1377 -1401 390 -1511 390 -1554
4611 7389 4502 7389 4611 6403 4502 6403 4458
-1401 1377 -1511 1377 -1401 390 -1511 390 -1554
0 2778 -109 2778 0 1792 -109 1792 -152
0 2778 -109 2778 0 1792 -109 1792 -153
4611 7389 4502 7389 4611 6403 4502 6403 4458
0 2778 -109 2778 0 1792 -109 1792 -153
-1380 1398 -1489 1398 -1380 412 -1489 412 -1533
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
1295 1295 1295 2398 1423 1571 1219 1295 1219
0 0 0 1103 128 275 -77 0 -77
0 0 0 1103 128 275 -77 0 -77
0 0 0 1103 128 275 -77 0 -77
0 0 0 1103 128 275 -76 0 -76
0 0 0 1103 128 275 -77 0 -77
4971 4971 4971 6074 5100 5247 4895 4971 4895
0 0 0 1103 128 275 -77 0 -77
0 0 0 1103 128 275 -77 0 -77
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
1295 2398 1219 1295 1423 1295 1295 1571 1219
0 1103 -77 0 128 0 0 275 -77
4971 6074 4895 4971 5100 4971 4971 5247 4895
0 1103 -77 0 128 0 0 275 -77
0 1103 -76 0 128 0 0 275 -76
0 1103 -77 0 128 0 0 275 -77
0 1103 -77 0 128 0 0 275 -77
0 1103 -77 0 128 0 0 275 -77
0 1103 -77 0 128 0 0 275 -77
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 -422 0 -422 0 0 0 0 -438
422 0 422 0 422 422 422 422 -16
0 -422 0 -422 0 0 0 0 -438
422 0 422 0 422 422 422 422 -16
0 -422 0 -422 0 0 0 0 -438
0 -422 0 -422 0 0 0 0 -438
0 -422 0 -422 0 0 0 0 -438
0 -422 0 -422 0 0 0 0 -438
438 16 438 16 438 438 438 438 0
0 975 827 827 827 827 827 827 827
-975 0 -147 -147 -147 -147 -147 -147 -147
-827 147 0 0 0 0 0 0 0
-827 147 0 0 0 0 0 0 0
-827 147 0 0 0 0 0 0 0
-827 147 0 0 0 0 0 0 0
-827 147 0 0 0 0 0 0 0
-827 147 0 0 0 0 0 0 0
-827 147 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 827 827 975 827 827 827 827 827
-827 0 0 147 0 0 0 0 0
-827 0 0 147 0 0 0 0 0
-975 -147 -147 0 -147 -147 -147 -147 -147
-827 0 0 147 0 0 0 0 0
-827 0 0 147 0 0 0 0 0
-827 0 0 147 0 0 0 0 0
-827 0 0 147 0 0 0 0 0
-827 0 0 147 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
0 0 0 0 0 0 0 0 0
)DISKDATA";
std::string read_binary(const char*path) {
    std::ifstream f(path,std::ios::binary);
    require(bool(f),"cannot open input file");
    return std::string(std::istreambuf_iterator<char>(f),std::istreambuf_iterator<char>());
}
int main(int argc,char**argv) {
    try {
        std::cout << std::unitbuf;
        if(argc==2 && std::string(argv[1])=="--extract-data") {
            // Recreate the two original arrays in the current directory.
            std::ofstream g("geometry.txt",std::ios::binary),f("fees.txt",std::ios::binary);
            require(bool(g)&&bool(f),"cannot write data");
            g<<GEOMETRY_DATA;
            f<<FEES_DATA;
            g.close();
            f.close();
            require(bool(g)&&bool(f),"data write failure");
            std::cout<<"Extracted original geometry.txt and fees.txt\n";
            return 0;
        }
        if(argc!=1&&argc!=3){
            std::cerr<<"Usage: "<<argv[0]<<" [geometry.txt fees.txt]\n       "<<argv[0]<<" --extract-data\n";
            return 2;
        }
        std::string geom=GEOMETRY_DATA,fees=FEES_DATA;
        if(argc==3){
            require(read_binary(argv[1])==geom&&read_binary(argv[2])==fees,"external files differ from embedded original arrays");
        }
        std::istringstream g(geom),f(fees);
        init_atan();
        read_data(g,f);
        init_tight();
        check_local();
        check_derivatives();
        check_angles();
        check_cycles();
        check_incidence();
        check_turns();
        geometry();
        fans();
        check_example();
        std::cout<<"PASS ALL FINITE AND CONTINUOUS CERTIFICATE CHECKS\n";
        return 0;
    }
    catch(const std::exception&e) {
        std::cerr<<"FAIL: "<<e.what()<<'\n';
        return 1;
    }
}
