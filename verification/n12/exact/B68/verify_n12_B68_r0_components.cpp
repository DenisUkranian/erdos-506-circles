// HISTORICAL NONCERTIFYING IMPLEMENTATION. Fixed initial wire order is not a universal exclusion.
// The supported proof path is run_full.sh / verify_restored_melchior.py.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <functional>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <string>
#include <unordered_set>
#include <utility>
#include <vector>
using namespace std;
using M=uint16_t; using U=uint64_t;
static int pc(M x){return popcount(x);} 

struct Bits{
 vector<U>w;
 Bits(){}
 Bits(int n,bool full=false):w((n+63)/64,full?~0ULL:0ULL){if(full&&n%64)w.back()=(1ULL<<(n%64))-1;}
 void set(int i){w[i>>6]|=1ULL<<(i&63);} void reset(int i){w[i>>6]&=~(1ULL<<(i&63));}
 bool empty()const{for(U x:w)if(x)return false;return true;}
 int count()const{int z=0;for(U x:w)z+=popcount(x);return z;}
 int first()const{for(int i=0;i<(int)w.size();++i)if(w[i])return 64*i+countr_zero(w[i]);return -1;}
 Bits operator&(Bits const&o)const{Bits z;z.w.resize(w.size());for(size_t i=0;i<w.size();++i)z.w[i]=w[i]&o.w[i];return z;}
};

struct Skeleton{
 static constexpr int N=12;
 struct Key{uint64_t p;uint32_t rem;bool operator==(Key const&o)const{return p==o.p&&rem==o.rem;}};
 struct Hash{size_t operator()(Key const&k)const{return size_t(k.p*11995408973635179863ULL ^ uint64_t(k.rem)*0x9e3779b97f4a7c15ULL);}};
 vector<M>ev;vector<int>sz;unordered_set<Key,Hash>dead;uint64_t nodes=0;
 uint64_t pack(array<uint8_t,N>const&p)const{uint64_t x=0;for(int i=0;i<N;++i)x|=uint64_t(p[i])<<(4*i);return x;}
 bool fire(array<uint8_t,N>const&p,M m,int&lo)const{
  int mn=N,mx=-1;for(int pos=0;pos<N;++pos)if((m>>p[pos])&1u){mn=min(mn,pos);mx=max(mx,pos);}if(mx-mn+1!=pc(m))return false;
  for(int pos=mn+1;pos<=mx;++pos)if(p[pos-1]>p[pos])return false;lo=mn;return true;
 }
 bool dfs(array<uint8_t,N>&p,uint32_t rem){
  ++nodes;if(!rem){for(int i=0;i<N;++i)if(p[i]!=N-1-i)return false;return true;}
  Key k{pack(p),rem};if(dead.count(k))return false;struct Q{int i,l,score;};vector<Q>q;
  for(int i=0;i<(int)ev.size();++i)if((rem>>i)&1u){int l;if(fire(p,ev[i],l)){
    reverse(p.begin()+l,p.begin()+l+sz[i]);int mob=0;for(int j=0;j<(int)ev.size();++j)if(j!=i&&((rem>>j)&1u)){int ll;mob+=fire(p,ev[j],ll);}reverse(p.begin()+l,p.begin()+l+sz[i]);q.push_back({i,l,mob-100*sz[i]});}}
  sort(q.begin(),q.end(),[](Q a,Q b){return a.score<b.score;});
  for(auto x:q){reverse(p.begin()+x.l,p.begin()+x.l+sz[x.i]);if(dfs(p,rem^(1u<<x.i)))return true;reverse(p.begin()+x.l,p.begin()+x.l+sz[x.i]);}
  dead.insert(k);return false;
 }
 bool run(vector<M>rich){
  array<array<char,N>,N>cov{};for(M m:rich){int z=pc(m);if(z<3||z>4)return false;ev.push_back(m);sz.push_back(z);
    for(int a=0;a<N;++a)if((m>>a)&1u)for(int b=0;b<a;++b)if((m>>b)&1u){if(cov[a][b]++)return false;}}
  for(int a=0;a<N;++a)for(int b=0;b<a;++b)if(!cov[a][b]){ev.push_back(M((1u<<a)|(1u<<b)));sz.push_back(2);}
  if(ev.size()>32)return false;int pairs=0;for(int z:sz)pairs+=z*(z-1)/2;if(pairs!=66)return false;
  array<uint8_t,N>p{};for(int i=0;i<N;++i)p[i]=i;uint32_t rem=ev.size()==32?~0u:((1u<<ev.size())-1u);return dfs(p,rem);
 }
};

struct Matching{uint16_t em=0;array<uint8_t,6>inc{};vector<int>edges;};
struct Comp{int s=0,w=0;};
struct PairChoice{int ia=0,ib=0;uint32_t key=0;};

static vector<pair<int,int>> E;
static vector<Matching> MM[4];

static void init_matchings(){
 for(int a=0;a<6;++a)for(int b=a+1;b<6;++b)E.push_back({a,b});
 for(int s=1;s<=3;++s){
  int n=E.size();
  for(int mask=0;mask<(1<<n);++mask)if(popcount((unsigned)mask)==s){
    int used=0;bool ok=true;Matching m;m.em=mask;
    for(int e=0;e<n;++e)if((mask>>e)&1){auto [a,b]=E[e];if((used>>a)&1||(used>>b)&1){ok=false;break;}used|=1<<a;used|=1<<b;m.inc[a]++;m.inc[b]++;m.edges.push_back(e);}if(ok)MM[s].push_back(m);
  }
 }
}

struct CaseSolver{
 string kind;int caseId=0;array<int,12>delta{},targetTotal{};array<int,6>tarA{},tarB{},degA{},degB{};vector<Comp>items;vector<M>lines,circles,witLines;vector<pair<int,int>> chosen;
 uint16_t usedA=0,usedB=0;uint64_t componentNodes=0,componentLeaves=0,tripleTests=0,cliqueNodes=0,lineCliques=0,skeletons=0,allowNodes=0;set<vector<M>>seenSkeleton;bool found=false;
 vector<vector<PairChoice>> choices;

 bool block_line_ok(int ea,int eb)const{
  auto [a1,a2]=E[ea];auto [b1,b2]=E[eb];M q=M((1u<<a1)|(1u<<a2)|(1u<<(6+b1))|(1u<<(6+b2)));
  for(M l:lines)if(pc(q&l)>2)return false;return true;
 }
 bool residual_bound(int pos)const{
  array<int,6>maxA{},maxB{};
  for(int j=pos;j<(int)items.size();++j){for(int v=0;v<6;++v){maxA[v]+=items[j].w;maxB[v]+=items[j].s;}}
  for(int v=0;v<6;++v){if(degA[v]>tarA[v]||degB[v]>tarB[v])return false;if(degA[v]+maxA[v]<tarA[v]||degB[v]+maxB[v]<tarB[v])return false;}
  return true;
 }
 bool skeleton_ok(vector<M>rich){sort(rich.begin(),rich.end());if(!seenSkeleton.insert(rich).second)return false;++skeletons;Skeleton s;bool ok=s.run(rich);allowNodes+=s.nodes;return ok;}
 bool triple_line_check(){
  ++tripleTests;M A=(1u<<6)-1,B=M(((1u<<6)-1)<<6);vector<M>large={A,B};large.insert(large.end(),lines.begin(),lines.end());large.insert(large.end(),circles.begin(),circles.end());vector<M>T;
  for(int a=0;a<12;++a)for(int b=a+1;b<12;++b)for(int c=b+1;c<12;++c){M t=M((1u<<a)|(1u<<b)|(1u<<c));bool cov=false;for(M q:large)if((q&t)==t){cov=true;break;}if(!cov){bool ok=true;for(M l:lines)if(pc(l&t)>1){ok=false;break;}if(ok)T.push_back(t);}}
  int need=18-(int)lines.size();if((int)T.size()<need)return false;
  vector<Bits>G(T.size(),Bits(T.size()));for(int i=0;i<(int)T.size();++i)for(int j=0;j<i;++j)if(pc(T[i]&T[j])<=1){G[i].set(j);G[j].set(i);}vector<int>cur;
  function<bool(Bits)>dfs=[&](Bits C){++cliqueNodes;if((int)cur.size()+C.count()<need)return false;Bits un=C;vector<int>ord,col;int cc=0;
    while(!un.empty()){++cc;Bits ind=un;while(!ind.empty()){int v=ind.first();un.reset(v);ind.reset(v);for(size_t z=0;z<ind.w.size();++z)ind.w[z]&=~G[v].w[z];ord.push_back(v);col.push_back(cc);}}
    for(int ii=(int)ord.size()-1;ii>=0;--ii){if((int)cur.size()+col[ii]<need)return false;int v=ord[ii];C.reset(v);cur.push_back(v);if((int)cur.size()==need){++lineCliques;vector<M>rich=lines;for(int x:cur)rich.push_back(T[x]);if(skeleton_ok(rich)){witLines=rich;return true;}}else if(dfs(C&G[v]))return true;cur.pop_back();}return false;};
  return dfs(Bits(T.size(),true));
 }
 void add_component_blocks(int ia,int ib){
  for(int ea:MM[items[chosen.size()].s][ia].edges)for(int eb:MM[items[chosen.size()].w][ib].edges){auto [a,b]=E[ea];auto [c,d]=E[eb];circles.push_back(M((1u<<a)|(1u<<b)|(1u<<(6+c))|(1u<<(6+d))));}
 }
 bool dfs(int pos,uint32_t lastKey){
  ++componentNodes;if(!residual_bound(pos))return false;
  if(pos==(int)items.size()){
    if(degA!=tarA||degB!=tarB)return false;++componentLeaves;
    if((int)circles.size()!=38-(int)lines.size()){cerr<<"circle count bug\n";exit(91);}if(triple_line_check()){found=true;return true;}return false;
  }
  bool same=pos>0&&items[pos].s==items[pos-1].s&&items[pos].w==items[pos-1].w;
  for(auto ch:choices[pos]){
    if(same&&ch.key<lastKey)continue;auto const&ma=MM[items[pos].s][ch.ia];auto const&mb=MM[items[pos].w][ch.ib];if((usedA&ma.em)||(usedB&mb.em))continue;
    bool ok=true;for(int v=0;v<6;++v)if(degA[v]+items[pos].w*ma.inc[v]>tarA[v]||degB[v]+items[pos].s*mb.inc[v]>tarB[v]){ok=false;break;}if(!ok)continue;
    usedA|=ma.em;usedB|=mb.em;for(int v=0;v<6;++v){degA[v]+=items[pos].w*ma.inc[v];degB[v]+=items[pos].s*mb.inc[v];}
    size_t old=circles.size();chosen.push_back({ch.ia,ch.ib});for(int ea:ma.edges)for(int eb:mb.edges){auto [a,b]=E[ea];auto [c,d]=E[eb];circles.push_back(M((1u<<a)|(1u<<b)|(1u<<(6+c))|(1u<<(6+d))));}
    if(dfs(pos+1,ch.key))return true;
    circles.resize(old);chosen.pop_back();for(int v=0;v<6;++v){degA[v]-=items[pos].w*ma.inc[v];degB[v]-=items[pos].s*mb.inc[v];}usedA^=ma.em;usedB^=mb.em;
  }
  return false;
 }
 bool run(){
  targetTotal.fill(0);for(int p=0;p<12;++p)targetTotal[p]=13-delta[p];lines.clear();
  if(kind=="t1"||kind=="t2_disjoint"||kind=="t2_share")lines.push_back(M((1u<<0)|(1u<<1)|(1u<<6)|(1u<<7)));
  if(kind=="t2_disjoint")lines.push_back(M((1u<<2)|(1u<<3)|(1u<<8)|(1u<<9)));
  if(kind=="t2_share")lines.push_back(M((1u<<0)|(1u<<2)|(1u<<8)|(1u<<9)));
  // Inputs tarA/tarB are circle targets; cross-check total targets minus fixed lines.
  array<int,12>chk=targetTotal;for(M l:lines)for(int p=0;p<12;++p)if((l>>p)&1u)--chk[p];for(int v=0;v<6;++v)if(chk[v]!=tarA[v]||chk[6+v]!=tarB[v]){cerr<<"target mismatch case "<<caseId<<"\n";return false;}
  sort(items.begin(),items.end(),[](Comp a,Comp b){if(a.s*a.w!=b.s*b.w)return a.s*a.w>b.s*b.w;if(a.s!=b.s)return a.s>b.s;return a.w>b.w;});
  choices.resize(items.size());for(int pos=0;pos<(int)items.size();++pos){auto it=items[pos];for(int ia=0;ia<(int)MM[it.s].size();++ia)for(int ib=0;ib<(int)MM[it.w].size();++ib){bool ok=true;for(int ea:MM[it.s][ia].edges)for(int eb:MM[it.w][ib].edges)if(!block_line_ok(ea,eb)){ok=false;break;}if(ok)choices[pos].push_back({ia,ib,(uint32_t(ia)<<16)|uint32_t(ib)});}}
  bool yes=dfs(0,0);return yes;
 }
};

int historical_noncertifying_main(int ac,char**av){
 if(ac<2||ac>3){cerr<<"usage: case_table [start:end]\n";return 64;}init_matchings();int lo=0,hi=1e9;if(ac==3){string s=av[2];auto q=s.find(':');lo=stoi(s.substr(0,q));hi=stoi(s.substr(q+1));}
 ifstream f(av[1]);if(!f){cerr<<"cannot open cases\n";return 66;}string line;int row=0,done=0;uint64_t totalNodes=0,totalLeaves=0,totalTests=0;bool any=false;
 while(getline(f,line)){if(line.empty())continue;if(row<lo){++row;continue;}if(row>=hi)break;istringstream in(line);CaseSolver s;int orbit,cls,n;in>>s.caseId>>s.kind>>orbit>>cls;for(int&i:s.delta)in>>i;for(int&i:s.tarA)in>>i;for(int&i:s.tarB)in>>i;in>>n;for(int i=0;i<n;++i){Comp c;in>>c.s>>c.w;s.items.push_back(c);}bool yes=s.run();++done;totalNodes+=s.componentNodes;totalLeaves+=s.componentLeaves;totalTests+=s.tripleTests;
  cout<<"CASE="<<s.caseId<<" kind="<<s.kind<<" orbit="<<orbit<<" class="<<cls<<" components="<<n<<" nodes="<<s.componentNodes<<" leaves="<<s.componentLeaves<<" tripleTests="<<s.tripleTests<<" cliqueNodes="<<s.cliqueNodes<<" lineCliques="<<s.lineCliques<<" skeletons="<<s.skeletons<<" allowNodes="<<s.allowNodes<<" result="<<(yes?"SURVIVOR":"NO")<<"\n";
  if(yes){cout<<"CIRCLES";for(M m:s.circles)cout<<' '<<m;cout<<"\nLINES";for(M m:s.lines)cout<<' '<<m;cout<<"\nRICH";for(M m:s.witLines)cout<<' '<<m;cout<<"\n";any=true;break;}++row;
 }
 cout<<"FINAL="<<(any?"SURVIVOR":"NO")<<" processed="<<done<<" totalNodes="<<totalNodes<<" totalLeaves="<<totalLeaves<<" totalTripleTests="<<totalTests<<" range="<<lo<<":"<<hi<<"\n";return any?2:0;
}

int main() {
  std::cerr << "NONCERTIFYING_LEGACY_ENGINE: fixed initial wire order does not prove nonexistence; run run_full.sh for the restored-Melchior proof.\n";
  return 64;
}
