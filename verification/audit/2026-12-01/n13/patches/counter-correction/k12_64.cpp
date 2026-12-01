#include "b81_input_checks.hpp"
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <sstream>
#include <string>
#include <vector>
using namespace std; using M=uint16_t; using U=uint64_t;
static int pc(M x){return popcount((unsigned)x);} 
struct LR{int d3,d4,d5,d6;};

struct Clique21 {
 vector<U> A; int target=0; long long nodes=0;
 bool dfs(U C,int d){
  ++nodes; if(d>=target)return true; if(d+popcount(C)<target)return false;
  vector<int> ord,col; U un=C; int cc=0;
  while(un){++cc; U I=un; while(I){int v=countr_zero(I); U b=1ULL<<v; un&=~b; I&=~b; I&=~A[v]; ord.push_back(v);col.push_back(cc);}}
  for(int i=(int)ord.size()-1;i>=0;--i){if(d+col[i]<target)return false;int v=ord[i];U b=1ULL<<v;if(!(C&b))continue;if(dfs(C&A[v],d+1))return true;C&=~b;}
  return false;
 }
 bool run(vector<M>const&T,vector<M>const&must,int need){
  target=need; nodes=0; if(need<=0)return true; vector<M>V;for(M t:T){bool g=1;for(M m:must)if(pc(t&m)>1){g=0;break;}if(g)V.push_back(t);} if((int)V.size()<need)return false;
  int n=V.size(); if(n>63){cerr<<"too many triples\n";exit(70);}A.assign(n,0);for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(pc(V[i]&V[j])<=1){A[i]|=1ULL<<j;A[j]|=1ULL<<i;}return dfs(n==64?~0ULL:((1ULL<<n)-1),0);
 }
};

struct Solver {
 int b3=0,b4=0,b5=0;
 vector<LR> allowed; vector<M> five,F,chosen; array<array<char,40>,13> ok{}; vector<U> adj; array<U,13> inc{};
 long long nodes=0,full=0,lineTests=0,lineNodes=0;
 void build(){
  array<int,13>d5{},d6{};for(M m:five)for(int p=0;p<13;p++)if(m>>p&1)d5[p]++;for(int p=0;p<6;p++)d6[p]=1;
  for(int p=0;p<13;p++)for(auto r:allowed)if(r.d5==d5[p]&&r.d6==d6[p]&&r.d3<=b3&&r.d4<=b4)ok[p][r.d4]=1;
  for(int p=0;p<13;p++){bool any=0;for(int x=0;x<=b4;x++)any|=ok[p][x];if(!any)return;}
  for(M m=0;m<(1u<<13);m++)if(pc(m)==4&&pc(m&63)<=2){bool g=1;for(M q:five)if(pc(m&q)>2){g=0;break;}if(g)F.push_back(m);} if(F.size()>63){cerr<<"F>63 "<<F.size()<<"\n";exit(71);}
  int n=F.size();adj.assign(n,0);for(int i=0;i<n;i++){for(int p=0;p<13;p++)if(F[i]>>p&1)inc[p]|=1ULL<<i;for(int j=0;j<i;j++)if(pc(F[i]&F[j])<=2){adj[i]|=1ULL<<j;adj[j]|=1ULL<<i;}}
 }
 bool reach(U C,array<int,13>const&d,int dep){int left=b4-dep;if(popcount(C)<left)return false;for(int p=0;p<13;p++){int av=popcount(C&inc[p]),hi=d[p]+min(left,av);bool yes=0;for(int x=d[p];x<=hi&&x<=b4;x++)if(ok[p][x]){yes=1;break;}if(!yes)return false;}return true;}
 int color(U C){int z=0;while(C){++z;U I=C;while(I){int v=countr_zero(I);U b=1ULL<<v;C&=~b;I&=~b;I&=~adj[v];}}return z;}
 vector<M> residual(){vector<char>cov(1<<13);vector<M>B={63};B.insert(B.end(),five.begin(),five.end());B.insert(B.end(),chosen.begin(),chosen.end());for(M b:B){vector<int>p;for(int i=0;i<13;i++)if(b>>i&1)p.push_back(i);for(int i=0;i<(int)p.size();i++)for(int j=i+1;j<(int)p.size();j++)for(int k=j+1;k<(int)p.size();k++)cov[(1<<p[i])|(1<<p[j])|(1<<p[k])]=1;}vector<M>R;for(M m=0;m<(1u<<13);m++)if(pc(m)==3&&!cov[m])R.push_back(m);return R;}
 bool line21(){++lineTests;auto R=residual();if((int)R.size()!=b3){cerr<<"bad residual "<<R.size()<<"\n";exit(72);}Clique21 C;
  // Melchior: any 21-line subfamily has excess <=12. Hence either one 5-line +20 triples, or 0..3 4-lines + remaining triples.
  for(M f:five){if(C.run(R,{f},20)){lineNodes+=C.nodes;return true;}lineNodes+=C.nodes;}
  if(C.run(R,{},21)){lineNodes+=C.nodes;return true;}lineNodes+=C.nodes;
  for(int i=0;i<b4;i++){if(C.run(R,{chosen[i]},20)){lineNodes+=C.nodes;return true;}lineNodes+=C.nodes;for(int j=i+1;j<b4;j++)if(pc(chosen[i]&chosen[j])<=1){if(C.run(R,{chosen[i],chosen[j]},19)){lineNodes+=C.nodes;return true;}lineNodes+=C.nodes;for(int k=j+1;k<b4;k++)if(pc(chosen[i]&chosen[k])<=1&&pc(chosen[j]&chosen[k])<=1){if(C.run(R,{chosen[i],chosen[j],chosen[k]},18)){lineNodes+=C.nodes;return true;}lineNodes+=C.nodes;}}}
  return false;
 }
 bool dfs(U C,int dep,array<int,13>d){++nodes;if(!reach(C,d,dep))return false;if(dep==b4){for(int p=0;p<13;p++)if(!ok[p][d[p]])return false;++full;return line21();}if(color(C)<b4-dep)return false;
  // Increasing-index exact clique enumeration.
  while(C){int v=countr_zero(C);U b=1ULL<<v;C&=~b;auto nd=d;for(int p=0;p<13;p++)if(F[v]>>p&1)nd[p]++;chosen.push_back(F[v]);U greater=C; if(dfs(greater&adj[v],dep+1,nd))return true;chosen.pop_back();}
  return false;
 }
 bool solve(){if(F.empty())return false;array<int,13>d{};U C=(1ULL<<F.size())-1;return dfs(C,0,d);}
};
int erdos506_original_main(int ac,char**av){if(ac!=7){cerr<<"b3 b4 b5 allowed.tsv five_systems.txt witness.txt\n";return 64;}int B3=stoi(av[1]),B4=stoi(av[2]),B5=stoi(av[3]);vector<LR>A;{ifstream in(av[4]);LR r;while(in>>r.d3>>r.d4>>r.d5>>r.d6)A.push_back(r);}ifstream in(av[5]);ofstream out(av[6]);string line;int sys=0,surv=0;long long nodes=0,full=0,lt=0,ln=0;while(getline(in,line)){if(line.empty())continue;stringstream ss(line);vector<M>five;int x;while(ss>>x)five.push_back(x);if((int)five.size()!=B5){cerr<<"bad five line\n";return 65;}Solver S;S.b3=B3;S.b4=B4;S.b5=B5;S.allowed=A;S.five=five;S.build();bool f=S.solve();++sys;nodes+=S.nodes;full+=S.full;lt+=S.lineTests;ln+=S.lineNodes;cout<<"system="<<sys<<" candidates="<<S.F.size()<<" nodes="<<S.nodes<<" full="<<S.full<<" lineTests="<<S.lineTests<<" lineNodes="<<S.lineNodes<<" result="<<(f?"LINE21":"NO")<<"\n";if(f){++surv;out<<"FIVE";for(M m:five)out<<' '<<m;out<<"\nFOUR";for(M m:S.chosen)out<<' '<<m;out<<"\n";}}
 cout<<"FINAL systems="<<sys<<" line21_survivors="<<surv<<" nodes="<<nodes<<" full_four_families="<<full<<" line_tests="<<lt<<" line_nodes="<<ln<<"\n";return surv?2:0;}

int main(int argc, char** argv) {
    try {
        const auto count = erdos506_audit::validate(argc, argv, false);
        std::cerr << "INPUT_VALIDATION=PASSED systems=" << count << "\n";
        std::ostringstream captured;
        auto* previous = std::cout.rdbuf(captured.rdbuf());
        int code;
        try { code = erdos506_original_main(argc, argv); }
        catch (...) { std::cout.rdbuf(previous); throw; }
        std::cout.rdbuf(previous);
        erdos506_audit::validate_output(captured.str(), code, count, argv[6], std::stoi(argv[3]), false, false);
        std::cerr << "OUTPUT_VALIDATION=PASSED systems=" << count << "\n";
        std::cout << captured.str();
        std::cout.flush();
        if (!std::cout.good()) throw std::runtime_error("terminal stdout write failure");
        return code;
    } catch (const std::exception& error) {
        std::cerr << "INPUT_OR_OUTPUT_VALIDATION=FAILED " << error.what() << "\n";
        return 65;
    }
}
