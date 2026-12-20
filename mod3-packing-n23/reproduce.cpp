// Deterministic reconstruction of the n=23 certificates. Compile with assertions enabled.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <vector>
using namespace std;
constexpr int n=23,N=1<<n;
constexpr int ODD=0x2aaaaa;  // bit 0 is the least significant
// Triple (a,b,rare[r]) is written in residue order. The zero word is not
// a 23-bit Ulam word, so 0 can denote an absent endpoint.
struct Pair{ int a=0,b=0; };
vector<uint8_t> U;
vector<int> owner(N,-1),idx(N,-1),rare;
vector<vector<Pair>> edges;
vector<Pair> chosen;
vector<int> order;
int score=0;

void generate(){
    vector<vector<uint8_t>> u(n+1);
    u[1]={1,1};
    for(int m=2;m<=n;++m){
        u[m].resize(1<<m);
        for(int w=0;w<(1<<m);++w){
            int hits=0;
            for(int k=1;k<m;++k){
                int a=w>>k,b=w&((1<<k)-1);
                if(u[m-k][a]&&u[k][b]&&(m!=2*k||a!=b)&&++hits==2)break;
            }
            u[m][w]=(hits==1);
        }
    }
    U=move(u[n]);
}
void put(int r,Pair p){
    assert(!chosen[r].a && owner[p.a]<0 && owner[p.b]<0);
    chosen[r]=p;
    owner[p.a]=owner[p.b]=r;
    ++score;
}
Pair drop(int r){
    Pair p=chosen[r];
    assert(p.a && owner[p.a]==r && owner[p.b]==r);
    owner[p.a]=owner[p.b]=-1;
    chosen[r]={};
    --score;
    return p;
}
// Every allowable triple is a directed two-edge path when odd bits
// (numbered from 0) are complemented. Enumerate via the unique middle word.
void init(){
    long long cnt=0;
    for(int w=0;w<N;++w) if(U[w]){
        if(w%3==2){idx[w]=rare.size();rare.push_back(w);}
    }
    edges.resize(rare.size());chosen.resize(rare.size());
    for(int w=0;w<N;++w)if(U[w]){
        int dn[n],up[n],nd=0,nu=0;
        for(int i=1;i<N;i*=2){
            int y=w^i;
            if(!U[y])continue;
            if((w^ODD)&i)dn[nd++]=y;else up[nu++]=y;
        }
        for(int i=0;i<nd;++i)for(int j=0;j<nu;++j){
            int v[3]={};
            v[dn[i]%3]=dn[i];v[w%3]=w;v[up[j]%3]=up[j];
            assert(v[0]&&v[1]&&v[2]);
            edges[idx[v[2]]].push_back({v[0],v[1]});
            ++cnt;
        }
    }
    for(int r=0;r<int(rare.size());++r){
        if(!edges[r].empty())order.push_back(r);
    }
    stable_sort(order.begin(),order.end(),[](int a,int b){return edges[a].size()<edges[b].size();});
    cout<<"edges "<<cnt<<" eligible rare "<<order.size()<<endl;
}
// Same coordinate order, descending backgrounds and last eligible corner
// of each residue as in the checkpoint. Only length 23 is packed.
void baseline(){
    for(int i=1;i<N;i*=2)for(int j=i*2;j<N;j*=2){
        int mask=(N-1)^(i|j);
        for(int w=mask;;w=(w-1)&mask){
            if(U[w]+U[w|i]+U[w|j]+U[w|i|j]>=3){
                int v[3]={};
                for(int x:{w,w|i,w|j,w|i|j})if(U[x]&&(x%3==2?!chosen[idx[x]].a:owner[x]<0))
                    v[x%3]=x;
                if(v[0]&&v[1]&&v[2])put(idx[v[2]],{v[0],v[1]});
            }
            if(!w)break;
        }
    }
    assert(score==386493);
    cout<<"baseline "<<score<<" triples, "<<3*score<<" words"<<endl;
}
void save(const char* name){
    ofstream f(name);
    for(int r=0;r<int(rare.size());++r)if(chosen[r].a)
        f<<chosen[r].a<<' '<<chosen[r].b<<' '<<rare[r]<<'\n';
    f.close();assert(f);
}
vector<uint8_t> locked;
int budget;
// Assign a free pair or displace exactly one other root, recursively.
bool chain(int r,int depth){
    if(--budget<0)return false;
    for(auto p:edges[r])if(owner[p.a]<0&&owner[p.b]<0){put(r,p);return true;}
    if(!depth)return false;
    locked[r]=1;
    for(auto p:edges[r]){
        int x=owner[p.a],y=owner[p.b],s=max(x,y);
        if(s<0||(x>=0&&y>=0&&x!=y)||locked[s])continue;
        Pair old=drop(s);put(r,p);
        if(chain(s,depth-1)){locked[r]=0;return true;}
        drop(r);put(s,old);
        if(budget<=0)break;
    }
    locked[r]=0;
    return false;
}
void trial(){
    locked.resize(rare.size());
    for(int d:{1,1,2,2,3,4,6,8,12,16}){
        int before=score;
        for(int r:order)if(!chosen[r].a){
            budget=400;
            chain(r,d);
        }
        cout<<"depth "<<d<<" gain "<<score-before<<" triples "<<score<<" words "<<3*score<<" remaining "<<order.size()-score<<endl;
    }
}
// The pending list grows by at most one per call. Max allowance is 63.
int todo[256];
// Pending roots are deliberately stored outside the call stack.
// Each recursive call restores its input list before returning.
bool tree(int count,int allowance){
    if(!count)return true;
    if(--budget<0||count>allowance)return false;
    // Choose the pending root of lowest degree and try 0,1,2 blockers.
    int rr=count-1;
    for(int i=0;i<count-1;++i)if(edges[todo[i]].size()<edges[todo[rr]].size())rr=i;
    swap(todo[rr],todo[count-1]);
    int r=todo[--count];locked[r]=1;
    bool ok=false;
    for(int k=0;k<=2&&count+k<allowance&&!ok&&budget>0;++k){
        for(auto p:edges[r]){
            int x=owner[p.a],y=owner[p.b];
            if(x<0)swap(x,y);
            if(x==y)y=-1;
            if((x>=0)+(y>=0)!=k)continue;
            if((x>=0&&locked[x])||(y>=0&&locked[y]))continue;
            Pair u,v;
            if(x>=0){todo[count]=x;u=drop(x);}
            if(y>=0){todo[count+1]=y;v=drop(y);}
            put(r,p);
            // The new assignment is locked until every displaced root is reinserted.
            ok=tree(count+k,allowance-1);
            if(ok)break;
            drop(r);
            if(x>=0)put(x,u);
            if(y>=0)put(y,v);
            if(budget<=0)break;
        }
    }
    locked[r]=0;todo[count]=r;swap(todo[rr],todo[count]);
    return ok;
}
void improve(){
    for(int d:{3,4,5,7,9,13,19,31,63}){
        int before=score;
        for(int r:order)if(!chosen[r].a){
            todo[0]=r;
            budget=1500;
            tree(1,d);
        }
        cout<<"tree "<<d<<" gain "<<score-before<<" triples "<<score<<" words "<<3*score<<" remaining "<<order.size()-score<<endl;
    }
}

// The small subset is a heuristic *search* for an obstruction. Its validity
// does not depend on the pruning rules. verify.cpp restores ALL original
// triples incident to the selected roots before proving the upper bound.
void find_subset(const char* path){
    vector<int> active;
    for(int r:order)if(edges[r].size()<=12)active.push_back(r);
    cout<<"roots with 1 to 12 options "<<active.size()<<endl;
    vector<int> seen(N);
    bool change;
    do{
        change=false;
        fill(seen.begin(),seen.end(),-1);
        for(int r:active)for(auto p:edges[r])for(int x:{p.a,p.b})if(x){
            if(seen[x]==-1)seen[x]=r;
            else if(seen[x]!=r)seen[x]=-2;
        }
        vector<int> keep;
        for(int r:active){
            auto& v=edges[r];
            bool removable=false;
            for(auto& p:v){
                if(seen[p.a]==r){p.a=0;change=true;} // private endpoint
                if(seen[p.b]==r){p.b=0;change=true;}
                if(!p.a&&!p.b)removable=true;
            }
            if(removable){change=true;continue;}
            vector<Pair> tmp;
            for(auto p:v){
                bool redundant=false;
                if(p.a&&p.b)for(auto q:v)
                    if((!q.a&&p.b==q.b)||(!q.b&&p.a==q.a)){redundant=true;break;}
                if(!redundant)tmp.push_back(p);
            }
            if(tmp.size()!=v.size())change=true;
            v.swap(tmp);keep.push_back(r);
        }
        active.swap(keep);
    }while(change);
    sort(active.begin(),active.end());
    ofstream f(path);
    for(int r:active)f<<rare[r]<<'\n';
    f.close();assert(f);
    cout<<"obstruction roots "<<active.size()<<endl;
}
int main(){
    generate();
    init();
    baseline();
    save("baseline.txt");
    trial();
    improve();
    save("matching.txt");
    find_subset("obstruction.txt");
}
