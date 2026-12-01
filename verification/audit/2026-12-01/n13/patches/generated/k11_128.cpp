#include "b81_input_checks.hpp"
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>
using namespace std; using M=uint16_t; using U=uint64_t; using X=__uint128_t;
static int pc(M x){return __builtin_popcount((unsigned)x);} static int pcX(X x){return __builtin_popcountll((uint64_t)x)+__builtin_popcountll((uint64_t)(x>>64));} static int tzX(X x){uint64_t lo=(uint64_t)x;return lo?__builtin_ctzll(lo):64+__builtin_ctzll((uint64_t)(x>>64));} static X bx(int i){return (X)1<<i;}
struct LR{int d3,d4,d5,d6;};
struct CliqueT{vector<U>A;int target=0;long long nodes=0;bool dfs(U C,int d){++nodes;if(d>=target)return true;if(d+__builtin_popcountll(C)<target)return false;vector<int>o,c;U un=C;int z=0;while(un){++z;U I=un;while(I){int v=__builtin_ctzll(I);U b=1ULL<<v;un&=~b;I&=~b;I&=~A[v];o.push_back(v);c.push_back(z);}}for(int i=(int)o.size()-1;i>=0;--i){if(d+c[i]<target)return false;int v=o[i];U b=1ULL<<v;if(!(C&b))continue;if(dfs(C&A[v],d+1))return true;C&=~b;}return false;}bool run(const vector<M>&T,const vector<M>&must,int need){target=need;nodes=0;if(need<=0)return true;vector<M>V;for(M t:T){bool g=1;for(M m:must)if(pc(t&m)>1){g=0;break;}if(g)V.push_back(t);}if((int)V.size()<need)return false;if(V.size()>63){cerr<<"triples>63\n";exit(81);}int n=V.size();A.assign(n,0);for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(pc(V[i]&V[j])<=1){A[i]|=1ULL<<j;A[j]|=1ULL<<i;}return dfs((1ULL<<n)-1,0);}};
struct Solver{int b3,b4,b5;vector<LR>allowed;vector<M>five,F,chosen;array<array<char,42>,13>ok{};vector<X>adj;array<X,13>inc{};long long nodes=0,full=0,lineTests=0,lineNodes=0;vector<M>wit4;string witType;
 void build(){array<int,13>d5{},d6{};for(M m:five)for(int p=0;p<13;p++)if(m>>p&1)d5[p]++;for(int p=0;p<6;p++)d6[p]=1;for(int p=0;p<13;p++)for(auto r:allowed)if(r.d5==d5[p]&&r.d6==d6[p]&&r.d3<=b3&&r.d4<=b4)ok[p][r.d4]=1;for(int p=0;p<13;p++){bool a=0;for(int x=0;x<=b4;x++)a|=ok[p][x];if(!a)return;}for(M m=0;m<(1u<<13);m++)if(pc(m)==4&&pc(m&63)<=2){bool g=1;for(M q:five)if(pc(m&q)>2){g=0;break;}if(g)F.push_back(m);}if(F.size()>127){cerr<<"F>127\n";exit(82);}int n=F.size();adj.assign(n,0);for(int i=0;i<n;i++){for(int p=0;p<13;p++)if(F[i]>>p&1)inc[p]|=bx(i);for(int j=0;j<i;j++)if(pc(F[i]&F[j])<=2){adj[i]|=bx(j);adj[j]|=bx(i);}}}
 bool reach(X C,const array<int,13>&d,int dep){int left=b4-dep;if(pcX(C)<left)return false;for(int p=0;p<13;p++){int av=pcX(C&inc[p]),hi=d[p]+min(left,av);bool y=0;for(int x=d[p];x<=hi&&x<=b4;x++)if(ok[p][x]){y=1;break;}if(!y)return false;}return true;}
 int color(X C){int z=0;while(C){++z;X I=C;while(I){int v=tzX(I);X b=bx(v);C&=~b;I&=~b;I&=~adj[v];}}return z;}
 vector<M>residual(){vector<char>cov(1<<13);vector<M>B={63};B.insert(B.end(),five.begin(),five.end());B.insert(B.end(),chosen.begin(),chosen.end());for(M b:B){vector<int>p;for(int i=0;i<13;i++)if(b>>i&1)p.push_back(i);for(int i=0;i<(int)p.size();i++)for(int j=i+1;j<(int)p.size();j++)for(int k=j+1;k<(int)p.size();k++)cov[(1<<p[i])|(1<<p[j])|(1<<p[k])]=1;}vector<M>R;for(M m=0;m<(1u<<13);m++)if(pc(m)==3&&!cov[m])R.push_back(m);return R;}
 bool line21(){++lineTests;auto R=residual();if((int)R.size()!=b3){cerr<<"bad residual "<<R.size()<<"\n";exit(83);}CliqueT C;for(M f:five){if(C.run(R,{f},20)){lineNodes+=C.nodes;witType="1P5+20T";return true;}lineNodes+=C.nodes;}if(C.run(R,{},21)){lineNodes+=C.nodes;witType="21T";return true;}lineNodes+=C.nodes;for(int i=0;i<b4;i++){if(C.run(R,{chosen[i]},20)){lineNodes+=C.nodes;witType="1Q+20T";return true;}lineNodes+=C.nodes;for(int j=i+1;j<b4;j++)if(pc(chosen[i]&chosen[j])<=1){if(C.run(R,{chosen[i],chosen[j]},19)){lineNodes+=C.nodes;witType="2Q+19T";return true;}lineNodes+=C.nodes;for(int k=j+1;k<b4;k++)if(pc(chosen[i]&chosen[k])<=1&&pc(chosen[j]&chosen[k])<=1){if(C.run(R,{chosen[i],chosen[j],chosen[k]},18)){lineNodes+=C.nodes;witType="3Q+18T";return true;}lineNodes+=C.nodes;}}}return false;}
 bool dfs(X C,int dep,array<int,13>d){++nodes;if(!reach(C,d,dep))return false;if(dep==b4){for(int p=0;p<13;p++)if(!ok[p][d[p]])return false;++full;if(line21()){wit4=chosen;return true;}return false;}if(color(C)<b4-dep)return false;while(C){int v=tzX(C);X b=bx(v);C&=~b;auto nd=d;for(int p=0;p<13;p++)if(F[v]>>p&1)nd[p]++;chosen.push_back(F[v]);if(dfs(C&adj[v],dep+1,nd))return true;chosen.pop_back();}return false;}
 bool solve(){if(F.empty())return false;array<int,13>d{};return dfs((((X)1)<<F.size())-1,0,d);}};
int erdos506_original_main(int ac,char**av){if(ac!=7){cerr<<"b3 b4 b5 allowed five witness\n";return 64;}int B3=stoi(av[1]),B4=stoi(av[2]),B5=stoi(av[3]);vector<LR>A;{ifstream in(av[4]);LR r;while(in>>r.d3>>r.d4>>r.d5>>r.d6)A.push_back(r);}ifstream in(av[5]);ofstream out(av[6]);string line;int sys=0,surv=0;long long nodes=0,full=0,lt=0,ln=0;while(getline(in,line)){if(line.empty())continue;stringstream ss(line);vector<M>five;int x;while(ss>>x)five.push_back(x);if((int)five.size()!=B5){cerr<<"bad five\n";return 65;}Solver S;S.b3=B3;S.b4=B4;S.b5=B5;S.allowed=A;S.five=five;S.build();bool f=S.solve();++sys;nodes+=S.nodes;full+=S.full;lt+=S.lineTests;ln+=S.lineNodes;cout<<"system="<<sys<<" candidates="<<S.F.size()<<" nodes="<<S.nodes<<" full="<<S.full<<" lineTests="<<S.lineTests<<" lineNodes="<<S.lineNodes<<" result="<<(f?S.witType:"NO")<<"\n";if(f){++surv;out<<"FIVE";for(M m:five)out<<' '<<m;out<<"\nFOUR";for(M m:S.wit4)out<<' '<<m;out<<"\nTYPE "<<S.witType<<"\n";}}cout<<"FINAL systems="<<sys<<" line21_survivors="<<surv<<" nodes="<<nodes<<" full_four_families="<<full<<" line_tests="<<lt<<" line_nodes="<<ln<<"\n";return surv?2:0;}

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
        erdos506_audit::validate_output(captured.str(), code, count, argv[6], std::stoi(argv[3]), false, true);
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
