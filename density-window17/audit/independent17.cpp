#include <algorithm>
#include <array>
#include <bit>
#include <cstdio>
#include <fstream>
#include <string>
#include <vector>
using namespace std;
// Independent exact split-of-vertices optimizer. No supplied C++ or Lean code reused.
constexpr int L=9,H=8,M=19683;
vector<vector<unsigned char>> legal(17);
int powers[L+1];
unsigned char low[256][M], weight[256][256], claimed[65536];
vector<int> highSets[128];
int arcs(int w,int length,int i,int lo,int hi){
 int mask=0;
 for(int j=max(lo,i+1);j<hi;j++){
  int len=j-i;
  int seg=(w>>(length-j))&((1<<len)-1);
  if(legal[len][seg])mask|=1<<(j-lo);
 }return mask;
}
int main(int argc,char**argv) {
 if(argc!=2)return 2;
 ifstream in(argv[1],ios::binary);
 if(!in.read(reinterpret_cast<char*>(claimed),65536)||in.get()!=EOF) return 3;
 legal[1]={1,1};
 for(int len=2;len<=16;len++){
  legal[len].resize(1<<len);
  for(int w=0;w<(1<<len);w++){
   int ways=0;
   for(int p=1;p<len;p++){
    int q=len-p, u=w>>q,v=w&((1<<q)-1);
    ways+=(p!=q||u!=v)&&legal[p][u]&&legal[q][v];
   }legal[len][w]=(ways==1);
  }
 }
 powers[0]=1;for(int i=1;i<=L;i++)powers[i]=3*powers[i-1];
 // At each low vertex encode the maximal allowed count of outgoing high neighbours
 // (saturated at 2), for a feasible low set. Fill all less restrictive queries by max-zeta.
 for(int prefix=0;prefix<256;prefix++){
  int rows[L];for(int i=0;i<L;i++)rows[i]=arcs(prefix,8,i,0,9);
  for(unsigned s=0;s<1u<<L;s++){
   int code=0;bool ok=true;
   for(int i=0;i<L;i++){
    int allowance=2;
    if(s>>i&1){int d=popcount(s&(unsigned)rows[i]);if(d>1){ok=false;break;}allowance=1-d;}
    code+=allowance*powers[i];
   }
   if(ok) low[prefix][code]=max<unsigned char>(low[prefix][code],popcount(s));
  }
  for(int i=0;i<L;i++)for(int a=M-1;a>=0;a--)if(a/powers[i]%3<2)
   low[prefix][a]=max(low[prefix][a],low[prefix][a+powers[i]]);
 }
 for(int suffix=0;suffix<128;suffix++){
  int rows[H];for(int i=0;i<H;i++)rows[i]=arcs(suffix,7,i,0,H);
  for(unsigned s=0;s<(1u<<H);s++){
   bool ok=true;for(int i=0;i<H;i++)if((s>>i&1)&&popcount(s&(unsigned)rows[i])>1)ok=false;
   if(ok)highSets[suffix].push_back(s);
  }
 }
 for(int p=0;p<256;p++)for(int q=0;q<256;q++) weight[p][q]=min(2,popcount((unsigned)(p&q)));
 unsigned long long total=0; int hist[18]={}, mismatch=0;
 for(int w=0;w<65536;w++){
  int row[L];for(int i=0;i<L;i++)row[i]=arcs(w,16,i,L,L+H);
  int best=0;
  for(unsigned s:highSets[w&127]){
   int code=0;for(int i=L-1;i>=0;i--)code=3*code+weight[row[i]][s];
   best=max(best,popcount(s)+(int)low[w>>8][code]);
  }
  if(claimed[w]!=best){if(!mismatch)printf("first mismatch lane %d got %d target %d\n",w,best,(int)claimed[w]);mismatch++;}
  ++hist[best];total+=best;
 }
 printf("65536 exact 9+8/zeta capacities; sum=%llu; per-lane inequalities=%d\n",total,mismatch);
 for(int k=0;k<=17;k++)if(hist[k])printf(" %d:%d",k,hist[k]);puts("");
 return mismatch || total!=556916;
}
