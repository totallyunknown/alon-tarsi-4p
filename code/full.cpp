// Copyright 2026 Nils Juenemann. Licensed under the Apache License, Version 2.0.
//
// Ancillary program for "Cyclic determinant coefficients, a congruence at orders 4p,
// and the Alon-Tarsi conjecture at order 124", Section 7.
//
// Program 3, for p = 7, 11, 13 only. Sums over all six coordinates of the pair sum at once (all
// supports, no shifts), ordering the four spatial columns of the pair sum, and computes both
// tensors at one orientation. It also evaluates the classes of colourings with two equal colours,
// which vanish by Lemma 6.8(a), and checks the total multiplicity of all classes.
//
// Build:  c++ -O3 -std=c++17 full.cpp -o full
// Run:    ./full P > classes.tsv        (P = 7, 11 or 13)
// Output: one line per class (u0..u3, mult, rows, sums, N = C(u) mod p, term = -mult * N mod p);
//         stderr ends with "p <p> c <c_p> d <864 c_p mod p> seconds <time>".
//
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <vector>
#include <numeric>
using namespace std;
using Row=array<int,4>;
using Vec=array<int,2>;
using Tensor=array<int64_t,16>;
struct State {Row key; int w,zero;};
struct Entry {Tensor tab[2]{}; int weight;};
int p,pp,iv[32],ifac[32];
vector<Row> rows;
vector<vector<int>> addition;
vector<int> minuskey;
void init(){
    pp=p*p;
    ifac[0]=1;
    for(int i=1;i<p;i++){
        for(int k=1;k<p;k++)if(i*k%p==1)iv[i]=k;
        ifac[i]=iv[i]*ifac[i-1]%p;
    }
    for(int i=0;i<p;i++)for(int j=0;j<p&&i+j<=p;j++)
      for(int k=0;k<p&&i+j+k<=p;k++)if(i+j+k)
        rows.push_back({i,j,k,p-i-j-k});
    rows.push_back({});
    addition.assign(pp,vector<int>(pp));
    for(int i=0;i<pp;i++){
        for(int j=0;j<pp;j++)addition[i][j]=(i%p+j%p)%p+p*((i/p+j/p)%p);
        minuskey.push_back((p-i%p)%p+p*((p-i/p)%p));
    }
}
int stab(Row t){
    int n=1;
    for(int i=1,j=1;i<4;i++){j=t[i]==t[i-1]?j+1:1;n*=j;}
    return n;
}
int orientation(Row x) {
    // This radix encoding orders the first three columns; the fourth is forced.
    return (x[0]*pp+x[1])*pp+x[2];
}
inline void update(Tensor& T,Vec *v,int w){
    for(int i=0;i<2;i++)for(int j=0;j<2;j++){
        int a=w*v[0][i]*v[1][j];
        for(int k=0;k<2;k++){
            int b=a*v[2][k];
            for(int l=0;l<2;l++)T[8*i+4*j+2*k+l]+=b*v[3][l];
        }
    }
}
int solve(Row u,int& count,int& countS,bool naive){
    int h=iv[(p+u[2]-u[3])%p];assert(h);
    vector<Row> L(pp);
    vector<int> factor(pp);
    for(int key=0;key<pp;key++){
        int i=key%p,j=key/p;
        int k=((p+u[3]-u[0])*i+(p+u[3]-u[1])*j)*h%p;
        int l=(3*p-i-j-k)%p;
        L[key]={i,j,k,l};
        factor[key]=ifac[i]*ifac[j]%p*ifac[k]%p*ifac[l]%p;
    }
    vector<State> states;
    for(auto x:rows)for(auto y:rows){
        int w=1,k=0,l=0;
        Row keys;
        for(int j=0;j<4;j++){
            int a=x[j]+p*y[j];keys[j]=a;
            w=w*factor[a]%p;
            k+=L[a][2];l+=L[a][3];
        }
        if(k<=p&&l<=p){
            int zero=int(x==Row{})+2*int(y==Row{})+4*int(!k)+8*int(!l);
            states.push_back({keys,w,zero});
        }
    }
    count=states.size();
    vector<int> address(pp*pp*pp,-1);
    vector<Entry> acc;
    acc.reserve(pp*pp*pp/16);
    for(auto& x:states){
        if(!naive&&!is_sorted(x.key.begin(),x.key.end()))continue;
        int w0=naive?x.w:x.w*iv[stab(x.key)%p]%p;
        for(auto& y:states){
            if(x.zero&y.zero)continue;
            Row t;
            for(int j=0;j<4;j++)t[j]=addition[x.key[j]][y.key[j]];
            // Sort the column positions by (s_j,j) and iterate all ties.
            Row order{0,1,2,3};
            if(!naive)sort(order.begin(),order.end(),[&](int a,int b){
                return 4*t[a]+a<4*t[b]+b;
            });
            for(int side=0;side<2;side++){
                Row q=order;
                if(side&&!naive)sort(q.begin(),q.end(),[&](int a,int b){
                    return 4*minuskey[t[a]]+a<4*minuskey[t[b]]+b;
                });
                Row s;
                for(int j=0;j<4;j++)s[j]=side?minuskey[t[q[j]]]:t[q[j]];
                int& slot=address[orientation(s)];
                if(slot==-2)continue;
                int pivot[4],w=naive?1:24/stab(s);
                for(int i=0;i<4;i++){
                    int a=0;
                    while(a<3&&!L[s[a]][i])a++;
                    if(a==3){slot=-2;break;}
                    pivot[i]=a;
                    w=w*(p-iv[L[s[a]][i]])%p;
                }
                if(slot==-2)continue;
                if(slot<0){slot=acc.size();acc.emplace_back();acc.back().weight=w;}
                auto& T=acc[slot].tab[side];
                // For each group of tied columns take the full symmetric group.
                int lo[4],hi[4],groups=0;
                for(int a=0,b;a<4;a=b){
                    b=a+1;while(b<4&&s[b]==s[a])b++;
                    if(!naive&&b>a+1){lo[groups]=a;hi[groups++]=b;}
                }
                while(true){
                    Vec v[4];bool good=true;
                    for(int i=0;i<4;i++){
                        int a=pivot[i],b=(a+1)%3,c=(a+2)%3;
                        int e=((x.zero>>i)&1)-((y.zero>>i)&1);
                        int xa=L[x.key[q[a]]][i]+3*e;
                        int xb=L[x.key[q[b]]][i]-e,xc=L[x.key[q[c]]][i]-e;
                        int sa=L[s[a]][i];
                        v[i]={(sa*xb-L[s[b]][i]*xa)%p,(sa*xc-L[s[c]][i]*xa)%p};
                        if(!v[i][0]&&!v[i][1]){good=false;break;}
                    }
                    if(good)update(T,v,w0*y.w%p);
                    int k=0;for(;k<groups;k++)
                        if(next_permutation(q.begin()+lo[k],q.begin()+hi[k]))break;
                    if(k==groups)break;
                }
            }
        }
    }
    countS=acc.size();
    int z=0;
    for(auto& e:acc)for(int mask=0;mask<16;mask++){
        int a=e.tab[0][mask]%p,b=e.tab[1][15-mask]%p;
        z=(z+(__builtin_parity(mask)?-1:1)*e.weight*a*b)%p;
    }
    return (z+p)%p;
}
int main(int argc,char** argv){
    assert(argc>=2);
    p=atoi(argv[1]);assert(p==7||p==11||p==13);
    bool raw=argc>2;assert(!raw||p==7);init();
    auto tic=chrono::steady_clock::now();
    int total=0,mult=0;
    cout<<"u0\tu1\tu2\tu3\tmult\trows\tsums\tN\tterm\n";
    auto add=[&](Row u,int w){
        int num,nS;int z=solve(u,num,nS,raw);
        total=(total+(p-1)*w*z)%p;mult+=w;
        for(int x:u)cout<<x<<"\t";
        cout<<w<<"\t"<<num<<"\t"<<nS<<"\t"<<z<<"\t"<<(p-1)*w*z%p<<endl;
    };
    add({0,1,0,1},3);
    for(int t=2;t<p;t++)if(t<=iv[t])add({0,0,1,t},t==p-1?6:12);
    for(int a=0;a<p;a++)for(int b=a+1;b<p;b++)for(int c=b+1;c<p;c++){
        int d=(3*p-a-b-c)%p;if(d<=c)continue;
        Row u{a,b,c,d};int h=0;
        for(int k=1;k<p;k++){
            Row v=u;for(auto& x:v)x=x*k%p;sort(v.begin(),v.end());
            if(v<u){h=0;break;}h+=(v==u);
        }
        if(h)add(u,24/h);
    }
    assert(mult+4==p*p+p+1);
    cerr<<"p "<<p<<" c "<<total<<" d "<<864*total%p<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-tic).count()<<endl;
}
