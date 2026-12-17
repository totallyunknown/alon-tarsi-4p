// Copyright 2026 Nils Juenemann. Licensed under the Apache License, Version 2.0.
//
// Ancillary program for "Cyclic determinant coefficients, a congruence at orders 4p,
// and the Alon-Tarsi conjecture at order 124", Section 7.
//
// Program 1. Evaluates the colour sum C(u) of (1.1) for every affine class of four distinct
// colours by Proposition 7.4, block by block: one colour is held fixed, the first colour s_0 of
// the pair-sum state is normalised under the 24 permutations of the spatial columns and under
// S -> -S (590 blocks at p = 31), and the two tensors T_S^+ and T_S^- are contracted.
// Independent of full.cpp.
//
// Build:  c++ -O3 -std=c++17 -pthread -DPRIME=31 blocks.cpp -o blocks31
// Run:    ./blocks31 THREADS [FIRST LAST [BLOCKS]] > classes.tsv
//         FIRST, LAST select the classes FIRST <= index < LAST; BLOCKS stops after that many blocks
//         (for timing only, then no values are printed).
// Output: one line per class: index, the representative B = {a,b,c,d} (centred: a+b+c+d = 0 mod p,
//         lexicographically least under scaling), mult = 24/h_B, rows = number of row states of
//         the class, N = C(B) mod p, term = -mult * N mod p. With all classes, stderr ends with
//         "p <p> c <c_p> digit <864 c_p mod p>", which is D_{4p}/p^17 mod p by Theorem 1.1.
//
#include <algorithm>
#include <array>
#include <atomic>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <string>
#include <thread>
#include <vector>
using namespace std;
#ifndef PRIME
#define PRIME 13
#endif
constexpr int p=PRIME,B=p-1,vol=p*p*p,N=1<<18;
static_assert(7<=p&&p<=31);
using Row=array<int,4>;
int reciprocal[p],weight[vol],packed[vol],opp[vol],modsum[N];
Row row[vol];
struct Element {int h;int w;};
vector<Element> legal;
int form(int x,int y,int a,int b){
    auto X=row[x],Y=row[y];
    int ans=0;
    for(int j=0;j<3;j++)ans=ans*p+(a*X[j]+b*Y[j])%p;
    return ans;
}
bool ok(int x){
    // Both sides of the pair must be realizable, with s nonzero.
    if(!x)return false;
    auto u=row[x];
    int n=0,m=0;for(auto a:u){n+=a;m+=a?p-a:0;}
    return n<=2*p&&m<=2*p;
}
struct Block {int s,m;};
vector<Block> blocks;
void prepare(){
    int g[p]={1};
    for(int i=1;i<p;i++){
        for(int j=1;j<p;j++)if(i*j%p==1)reciprocal[i]=j;
        g[i]=g[i-1]*reciprocal[i]%p;
    }
    for(int x=0;x<vol;x++){
        int a=x/(p*p),b=x/p%p,c=x%p,d=(3*p-a-b-c)%p;
        row[x]={a,b,c,d};packed[x]=(a<<12)+(b<<6)+c;
        if(a+b+c+d<=p){
            weight[x]=g[a]*g[b]%p*g[c]%p*g[d]%p;
            legal.push_back({x,weight[x]});
        }
    }
    for(int x=0;x<N;x++)modsum[x]=((x>>12)%p*p+((x>>6)&63)%p)*p+(x&63)%p;
    int kept=0,total=0;
    for(int x=0;x<vol;x++)opp[x]=form(x,0,B,0);
    for(int x=1;x<vol;x++)if(ok(x)){
        total++;
        auto a=row[x],b=row[opp[x]];
        if(!is_sorted(a.begin(),a.end()))continue;
        sort(b.begin(),b.end());
        if(b<a)continue;
        int n=(a==b?1:2);
        int q=0;do{q++;}while(next_permutation(a.begin(),a.end()));
        blocks.push_back({x,n*q});kept+=n*q;
    }
    assert(total==kept);
}
struct Label{int a,b;};
struct Item {
    int t; // packed second color
    int w;
    int x[3];
};
struct Family{
    vector<vector<Item>> codes;
    Label l[4];
    int size=0;
    Family(Row u):codes(vol){
        // u[2]!=u[3], solve for colors 2 and 3.
        assert(u[2]!=u[3]);
        int r=reciprocal[(p+u[2]-u[3])%p];
        int a=(p+u[3]-u[0])*r%p,b=(p+u[3]-u[1])*r%p;
        l[0]={1,0};l[1]={0,1};l[2]={a,b};l[3]={B-a,B-b};
        for(auto X:legal)for(auto Y:legal){
            int x=X.h,y=Y.h;
            int k=form(x,y,a,b);
            if(!weight[k])continue;
            int t=form(x,y,B-a,B-b);
            if(!weight[t])continue;
            int w=X.w*Y.w%p*weight[k]%p*weight[t]%p;
            codes[x].push_back({packed[y],w,{y,k,t}});size++;
        }
    }
};
struct Basis{
    int i,j,k,vi,vj,vk;
    void reset(int s){
        auto v=row[s];
        i=(v[0]!=0?0:v[1]!=0?1:2);
        j=(i+1)%3;k=(i+2)%3;
        vi=v[i];vj=v[j];vk=v[k];assert(vi);
    }
    bool project(int x,int y,int r[2])const{
        // Compute q_s in a common orientation, including the zero-row correction.
        auto& a=row[x];
        int e=(!x)-(!y);
        int f=a[i]+3*e;
        int u=vi*(a[j]-e)-vj*f,v=vi*(a[k]-e)-vk*f;
        r[0]=u%p;r[1]=v%p;
        return r[0]||r[1];
    }
};
struct Column{
    Basis basis[3];int w;
};
using Acc=array<int64_t,16>;
struct Space{
    vector<Column> col;
    vector<int16_t> lookup;
    vector<int> ids;
    vector<Acc> pos,neg;
    Space():col(vol),lookup(N,-1),pos(vol),neg(vol){}
    int run(const Family& F,int s){
        ids.clear();
        Basis first;first.reset(s);
        int index=0;
        for(int t=1;t<vol;t++){
            if(!ok(t))continue;
            auto& C=col[index];C.w=reciprocal[first.vi];
            bool allow=true;
            for(int i=1;i<4;i++){
                auto [a,b]=F.l[i];int u=form(s,t,a,b);
                if(!ok(u)){allow=false;break;}
                C.basis[i-1].reset(u);
                C.w=C.w*reciprocal[C.basis[i-1].vi]%p;
            }
            if(!allow)continue;
            ids.push_back(t);index++;
        }
        if(!index)return 0;
        for(int side=0;side<2;side++){
            int sigma=side?opp[s]:s;
            Acc *table=side?neg.data():pos.data();
            fill_n(table,index,Acc{});
            // Encode the allowed second-color pair sums, including integer carries.
            for(int j=0;j<index;j++){
                int t=side?opp[ids[j]]:ids[j];
                int x=packed[t];
                for(int d:{0,p})for(int e:{0,p<<6})for(int f:{0,p<<12})
                    lookup[x+d+e+f]=j;
            }
            for(auto X:legal){
                int x=X.h,y=modsum[packed[sigma]+packed[opp[x]]];
                if(x>=y||F.codes[y].empty())continue;
                int r0[2];
                if(!first.project(x,y,r0))continue;
                auto& Y=F.codes[y];
                for(auto& a:F.codes[x]){
                    int u0=r0[0]*a.w%p,u1=r0[1]*a.w%p;
                    auto *ref=lookup.data()+a.t;
                    for(auto& b:Y){
                        int ix=ref[b.t];
                        if(ix<0)continue;
                        const Basis* z=col[ix].basis;
                        int v[2],w[2],t[2];
                        if(!z[0].project(a.x[0],b.x[0],v)
                           ||!z[1].project(a.x[1],b.x[1],w)
                           ||!z[2].project(a.x[2],b.x[2],t))continue;
                        auto& S=table[ix];
                        int l[4]={u0*v[0],u0*v[1],u1*v[0],u1*v[1]};
                        int m[4]={w[0]*t[0],w[0]*t[1],w[1]*t[0],w[1]*t[1]};
                        for(int i=0;i<4;i++){
                            int q=l[i]*b.w;
                            for(int j=0;j<4;j++)S[4*i+j]+=q*m[j];
                        }
                    }
                }
            }
            fill(lookup.begin(),lookup.end(),-1);
        }
        int val=0;
        for(int j=0;j<index;j++){
            int q=0;
            for(int a=0;a<16;a++){
                int x=pos[j][a]%p,y=neg[j][a^15]%p;
                q+=(__builtin_parity(a)?-1:1)*x*y;
            }
            val=(val+col[j].w*q)%p;
        }
        // Both tensors used only x<y. Reversing a pair gives four minus signs.
        return (4*val%p+p)%p;
    }
};
struct Channel { Row u;int mult; };
vector<Channel> colors(){
    vector<Channel> ans;
    for(int a=0;a<p;a++)for(int b=a+1;b<p;b++)for(int c=b+1;c<p;c++){
        int d=(3*p-a-b-c)%p;if(d<=c)continue;
        Row u{a,b,c,d};int h=0;
        for(int k=1;k<p;k++){
            Row v=u;for(auto& x:v)x=x*k%p;sort(v.begin(),v.end());
            if(v<u){h=0;break;}h+=(v==u);
        }
        if(h)ans.push_back({u,24/h});
    }
    return ans;
}
int main(int argc,char** argv){
    assert(argc>=2);
    prepare();auto all=colors();
    int jobs=atoi(argv[1]),lo=argc>=4?atoi(argv[2]):0,hi=argc>=4?atoi(argv[3]):int(all.size());
    assert(0<=lo&&lo<hi&&hi<=int(all.size())&&jobs>0);
    int end=argc>=5?min(atoi(argv[4]),int(blocks.size())):int(blocks.size());
    cerr<<"p "<<p<<" channels "<<all.size()<<" blocks "<<blocks.size()<<" stop "<<end<<"\n";
    auto start=chrono::steady_clock::now();
    cout<<"index\ta\tb\tc\td\tmult\trows\tN\tterm\n";
    int total=0;
    for(int k=lo;k<hi;k++){
        auto [u,m]=all[k]; Family F(u);
        atomic<int> work{0};vector<thread> threads;vector<int> vals(end);
        for(int j=0;j<jobs;j++)threads.emplace_back([&]{
            Space space;
            for(;;){
                int i=work.fetch_add(1);if(i>=end)break;
                vals[i]=blocks[i].m*space.run(F,blocks[i].s)%p;
            }
        });
        for(auto& t:threads)t.join();
        cerr<<k<<" elapsed "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<" seconds\n";
        if(end!=int(blocks.size()))continue;
        int n=accumulate(vals.begin(),vals.end(),0)%p;
        int v=(p-1)*m*n%p;
        total=(total+v)%p;
        cout<<k;for(int a:u)cout<<"\t"<<a;
        cout<<"\t"<<m<<"\t"<<F.size<<"\t"<<n<<"\t"<<v<<endl;
    }
    if(!lo&&hi==int(all.size())&&end==int(blocks.size()))
        cerr<<"p "<<p<<" c "<<total<<" digit "<<864*total%p<<"\n";
}
