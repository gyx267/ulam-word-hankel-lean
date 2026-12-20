// Standalone certificate checker. ISO C++17. No data or code from the search is linked.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <sstream>
#include <iostream>
#include <map>
#include <numeric>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>
using namespace std;
int n=23,N=1<<n,rare=0;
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
    cout<<"U"<<n<<" "<<u[n].size()<<" residues "<<c[0]<<' '<<c[1]<<' '<<c[2]<<'\n';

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
        check(isU[c]&&c%3==rare&&id[c]<0,"invalid or repeated obstruction root");
        id[c]=int(subset.size());subset.push_back(c);
    }
    check(f.eof()&&!f.bad(),"wrong subset size or read error");
    choices.resize(subset.size());
}
int certify_lower(istream& f){
    int count=0;
    while(f>>ws&&!f.eof()){
        int x[3];
        for(int r=0;r<3;++r){
            int w=x[r]=read_number(f);
            check(w%3==(rare+1+r)%3&&isU[w],"residue or membership failure");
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
int enumerate_faces(ifstream& ranks, ostream& decoded){
    vector<Pair> row;
    // Every triple has one root c of the rare residue. Try the three pairs of other
    // corners of each face through c. No assumption on parity or orientation.
    long long total=0;
    for(int c=rare;c<N;c+=3)if(isU[c]){
        int r=id[c];row.clear();
        auto record=[&](int a,int b){
            if(!isU[a]||!isU[b])return;
            if(a%3==(rare+2)%3)swap(a,b);
            if(a%3!=(rare+1)%3||b%3!=(rare+2)%3)return;
            eligible[a]=eligible[b]=eligible[c]=1;
            if(r>=0)choices[r].emplace_back(a,b);
            row.emplace_back(a,b);
            ++total;
        };
        for(int i=0;i<n;++i)for(int j=0;j<i;++j){
            int x=c^(1<<i),y=c^(1<<j),z=x^(1<<j);
            record(x,y);record(x,z);record(y,z);
        }
        int k=ranks.get();
        check(k>=0&&k<=int(row.size()),"missing or invalid rank");
        if(k){
            sort(row.begin(),row.end());
            auto [a,b]=row[k-1];
            decoded<<a<<' '<<b<<' '<<c<<'\n';
        }
    }
    check(ranks.get()==EOF&&!ranks.bad(),"excess ranks or read error");
    Counts e{};
    for(int x=0;x<N;++x)if(eligible[x])++e[x%3];
    cout<<"candidates "<<total<<" eligible "<<e[0]<<' '<<e[1]<<' '<<e[2]<<'\n';
    check(e[rare]==*min_element(e.begin(),e.end()),"wrong rare class");
    for(auto& v:choices)check(!v.empty(),"ineligible obstruction root");
    return e[rare];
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
        check(g.size()<=11,"unexpected component size");
        best=0;dfs(g,0,0);
        int k=int(g.size());miss+=k-best;
        ++freq[{k,k-best}];largest=max(largest,k);
    }
    cout<<"roots "<<subset.size()<<" incident triples "<<size<<" components "<<groups.size()
        <<" largest checked "<<largest<<" maximum on subset "<<subset.size()-miss<<" deficit "<<miss<<'\n';
    cout<<"roots_per_component missed_per_component multiplicity\n";
    for(auto [p,k]:freq)cout<<p.first<<" "<<p.second<<" "<<k<<'\n';
    return miss;
}
int main(int argc,char**argv){
    try{
        check(argc==4,"usage: verify n obstruction.txt decoded-ranks.bin");
        n=stoi(argv[1]);if(n<20||n>23)return 1;N=1<<n;
        rare=(n%2==1?2:0);
        make_words();
        read_subset(argv[2]);
        ifstream ranks(argv[3],ios::binary);
        check(ranks.is_open(),"cannot open ranks");
        stringstream decoded;
        int all=enumerate_faces(ranks,decoded);
        check(bool(decoded),"matching decode error");
        int lower=certify_lower(decoded);
        int upper=all-deficit();
        check(lower==upper,"uncertified optimum");
        cout<<"PASS n="<<n<<" eligible="<<all<<" lower="<<lower<<" upper="<<upper<<" deficiency=["<<all-upper<<","<<all-lower<<"]\n";
    }catch(const exception& e){cerr<<"FAIL "<<e.what()<<'\n';return 1;}
}
