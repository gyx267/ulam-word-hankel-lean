// Standalone certificate checker. ISO C++17. No data or code from the search is linked.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <bitset>
#include <set>
#include <iostream>
#include <map>
#include <numeric>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>
using namespace std;
constexpr int n=23,N=1<<n;
using Pair=pair<int,int>;
void check(bool b,const string& msg){if(!b)throw runtime_error(msg);}
using Counts=array<int,3>;
vector<uint8_t> isU(N), eligible(N), busy(N);
vector<int> subset, id(N,-1);
vector<vector<Pair>> choices;
void make_words(){
    // Enumerate ordered concatenations of known words, lengths kept separately.
    vector<vector<int>> u(n+1);
    u[1]={0,1};
    for(int m=2;m<=n;m++){
        vector<uint8_t> ways(1<<m); // at most m-1 cuts
        for(int i=1;i<m;i++){
            int j=m-i;
            for(int a:u[i])for(int b:u[j])
                if(i!=j||a!=b)++ways[(a<<j)+b];
        }
        for(int x=0;x<(1<<m);++x)if(ways[x]==1)u[m].push_back(x);
    }
    Counts c{};
    for(int x:u[n]){isU[x]=1;++c[x%3];}
    cout<<"U23 "<<u[n].size()<<" residues "<<c[0]<<' '<<c[1]<<' '<<c[2]<<'\n';
    check(c==Counts{626660,626660,464428},"U counts");
}
int read_number(istream& f){
    int x;
    check(bool(f>>x)&&x>=0&&x<N,"invalid word");
    return x;
}
void read_subset(const char* path){
    ifstream f(path);check(f.is_open(),"cannot open subset");
    while(f>>ws&&!f.eof()){
        int c=read_number(f);
        check(isU[c]&&c%3==2&&id[c]<0,"invalid or repeated obstruction root");
        id[c]=int(subset.size());subset.push_back(c);
    }
    check(f.eof()&&!f.bad()&&subset.size()==2220,"wrong subset size or read error");
    choices.resize(subset.size());
}
int certify_lower(const char* path){
    ifstream f(path);check(f.is_open(),"cannot open matching");
    int count=0;
    while(f>>ws&&!f.eof()){
        int x[3];
        for(int r=0;r<3;++r){
            int w=x[r]=read_number(f);
            check(w%3==r&&isU[w],"residue or membership failure");
            check(!busy[w],"word used at least twice");
            busy[w]=1;
        }
        int m=(x[0]^x[1])|(x[0]^x[2]);
        m&=m-1;
        check(m && !(m&(m-1)),"not exactly two varying positions");
        ++count;
    }
    check(f.eof()&&!f.bad(),"matching read error");
    fill(busy.begin(),busy.end(),0);
    cout<<"matching "<<count<<" triples, "<<3*count<<" words\n";
    return count;
}
int enumerate_faces(){
    // Every triple has one root c of residue 2. Try the three pairs of other
    // corners of each face through c. No assumption on parity or orientation.
    long long total=0;
    for(int c=2;c<N;c+=3)if(isU[c]){
        int r=id[c];
        auto record=[&](int a,int b){
            if(!isU[a]||!isU[b])return;
            if(a%3==1)swap(a,b);
            if(a%3!=0||b%3!=1)return;
            eligible[a]=eligible[b]=eligible[c]=1;
            if(r>=0)choices[r].emplace_back(a,b);
            ++total;
        };
        for(int i=0;i<n;++i)for(int j=0;j<i;++j){
            int x=c^(1<<i),y=c^(1<<j),z=x^(1<<j);
            record(x,y);record(x,z);record(y,z);
        }
    }
    Counts e{};
    for(int x=0;x<N;++x)if(eligible[x])++e[x%3];
    cout<<"candidates "<<total<<" eligible "<<e[0]<<' '<<e[1]<<' '<<e[2]<<'\n';
    check(total==8096892 && e==Counts{606978,606978,459464},"eligibility counts");
    for(auto& v:choices)check(!v.empty(),"ineligible obstruction root");
    return e[2];
}
int best;
void dfs(const vector<int>& g,int i,int taken){
    best=max(best,taken);
    if(taken+int(g.size())-i<=best)return; // even covering all others cannot help
    for(auto [a,b]:choices[g[i]])if(!busy[a]&&!busy[b]){
        busy[a]=busy[b]=1;
        dfs(g,i+1,taken+1);
        busy[a]=busy[b]=0;
    }
    dfs(g,i+1,taken); // skip this root
}
// Supplementary explanation. For a set S of partner words, count roots
// every one of whose options intersects S. At most |S| of them can be used.
// Search over shared partners only. The DFS bound is independent of this step.
set<int> partners,forced,exceptional;
void explain(const vector<int>& g,int loss){
    if(!loss)return;
    map<int,set<int>> occ;
    for(int r:g)for(auto [a,b]:choices[r]){
        occ[a].insert(r);occ[b].insert(r);
    }
    map<int,unsigned> bit;
    int nbits=0;
    for(auto& [x,v]:occ)if(v.size()>1){
        check(nbits<20,"unexpectedly large component");
        bit[x]=1u<<nbits++;
    }
    vector<vector<unsigned>> masks;
    for(int r:g){
        masks.emplace_back();
        for(auto [a,b]:choices[r])masks.back().push_back(bit[a]|bit[b]);
    }
    int high=0;
    unsigned chosen=0;
    for(unsigned s=1;s<(1u<<nbits);++s){
        int value=-int(bitset<32>(s).count());
        if(value+int(g.size())<=high)continue;
        for(const auto& row:masks){
            bool hit=true;
            for(unsigned p:row)if(!(s&p)){hit=false;break;}
            value+=hit;
        }
        if(value>high){high=value;chosen=s;}
        if(high==loss)break;
    }
    if(high==loss){
        for(auto [x,b]:bit)if(chosen&b)partners.insert(x);
        for(int r:g){
            bool hit=true;
            for(auto [a,b]:choices[r])if(!partners.count(a)&&!partners.count(b)){hit=false;break;}
            if(hit)forced.insert(r);
        }
    }else{
        check(g.size()==4&&loss==1,"unexpected exceptional component");
        cout<<"four-root obstruction";
        for(int r:g){exceptional.insert(subset[r]);cout<<' '<<subset[r];}
        cout<<'\n';
    }
}
void review_capacity(int miss){
    for(int r:forced){
        check(!exceptional.count(subset[r]),"exceptional overlap");
        for(auto [a,b]:choices[r])check(partners.count(a)||partners.count(b),"unhit option");
    }
    set<int> expected;
    for(int x:{5954105,1612337,1219124,1219121}){
        int y=0;
        for(int i=0;i<n;i++)y=2*y+((x>>i)&1);
        for(int z:{x,y,N-1-x,N-1-y})expected.insert(z);
    }
    check(expected.size()==16&&expected==exceptional,"wrong exceptional roots");
    cout<<"capacity bound "<<forced.size()<<" forced roots, "<<partners.size()
        <<" partners, plus 4 four-root obstructions\n";
    check(int(forced.size())-int(partners.size())+4==miss,"capacity check");
}
int deficit(){
    // Connect roots whenever their original, unpruned options share a word.
    vector<int> parent(subset.size());iota(parent.begin(),parent.end(),0);
    auto root=[&](int x){while(parent[x]!=x)x=parent[x];return x;};
    map<int,int> first;
    int size=0;
    for(int i=0;i<int(subset.size());++i){
        for(auto [a,b]:choices[i]){
            ++size;
            for(int w:{a,b}){
                auto [it,fresh]=first.emplace(w,i);
                if(!fresh)parent[root(i)]=root(it->second);
            }
        }
    }
    map<int,vector<int>> groups;
    for(int i=0;i<int(subset.size());++i)groups[root(i)].push_back(i);
    int miss=0,largest=0;
    map<Pair,int> freq;
    for(auto& entry:groups){
        auto& g=entry.second;
        stable_sort(g.begin(),g.end(),[](int i,int j){return choices[i].size()<choices[j].size();});
        check(g.size()<=11,"oversized obstruction component");
        best=0;dfs(g,0,0);
        int k=int(g.size());miss+=k-best;
        explain(g,k-best);
        ++freq[{k,k-best}];largest=max(largest,k);
    }
    cout<<"roots "<<subset.size()<<" incident triples "<<size<<" components "<<groups.size()
        <<" largest "<<largest<<" maximum on subset "<<subset.size()-miss<<" deficit "<<miss<<'\n';
    cout<<"roots_per_component missed_per_component multiplicity\n";
    for(auto [p,k]:freq)cout<<p.first<<" "<<p.second<<" "<<k<<'\n';
    review_capacity(miss);
    return miss;
}
// Optional certificate for the short, separate Python proof.
void export_counts(const char* path){
    ofstream out(path);
    for(int x=2;x<N;x+=3)if(isU[x]&&!eligible[x])out<<"Z "<<x<<'\n';
    for(int r:forced)out<<"R "<<subset[r]<<'\n';
    for(int x:partners)out<<"S "<<x<<'\n';
    out.close();check(bool(out),"cannot write counts");
}
int main(int argc,char** argv){
    try{
        check(argc>=3&&argc<=5,"usage: verify matching.txt obstruction.txt [baseline.txt [counts-out.txt]]");
        make_words();
        read_subset(argv[2]);
        int lower=certify_lower(argv[1]);
        if(argc>=4)check(certify_lower(argv[3])==386493,"baseline size");
        int all=enumerate_faces();
        int upper=all-deficit();
        check(lower==upper,"lower and upper bounds differ");
        if(argc==5)export_counts(argv[4]);
        cout<<"PASS optimum "<<lower<<" triples, "<<3*lower<<" words\n";
    }catch(const exception& e){cerr<<"FAIL "<<e.what()<<'\n';return 1;}
}
