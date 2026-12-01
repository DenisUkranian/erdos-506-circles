#include "b81_input_checks.hpp"
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <functional>
#include <iostream>
#include <numeric>
#include <sstream>
#include <string>
#include <vector>
using namespace std;using M=uint16_t;using U=uint64_t;static int pc(M x){return __builtin_popcount((unsigned)x);} 
struct Bits{vector<U>w;Bits()=default;explicit Bits(int n,bool f=false):w((n+63)/64,f?~0ULL:0ULL){if(f&&n%64)w.back()=(1ULL<<(n%64))-1;}void set(int i){w[i>>6]|=1ULL<<(i&63);}void reset(int i){w[i>>6]&=~(1ULL<<(i&63));}bool test(int i)const{return(w[i>>6]>>(i&63))&1;}bool empty()const{for(U x:w)if(x)return false;return true;}int count()const{int z=0;for(U x:w)z+=__builtin_popcountll(x);return z;}int first()const{for(int i=0;i<(int)w.size();i++)if(w[i])return 64*i+__builtin_ctzll(w[i]);return-1;}Bits operator&(Bits const&b)const{Bits z;z.w.resize(w.size());for(int i=0;i<(int)w.size();i++)z.w[i]=w[i]&b.w[i];return z;}};
struct LR{int d3,d4,d5,d6;};
struct CT{vector<U>A;int t;long long nodes=0;bool dfs(U C,int d){++nodes;if(d>=t)return true;if(d+__builtin_popcountll(C)<t)return false;vector<int>o,c;U un=C;int z=0;while(un){++z;U I=un;while(I){int v=__builtin_ctzll(I);U b=1ULL<<v;un&=~b;I&=~b;I&=~A[v];o.push_back(v);c.push_back(z);}}for(int i=o.size()-1;i>=0;--i){if(d+c[i]<t)return false;int v=o[i];U b=1ULL<<v;if(!(C&b))continue;if(dfs(C&A[v],d+1))return true;C&=~b;}return false;}bool run(vector<M>const&T,vector<M>const&must,int need){t=need;nodes=0;vector<M>V;for(M x:T){bool g=1;for(M m:must)if(pc(x&m)>1){g=0;break;}if(g)V.push_back(x);}if((int)V.size()<need)return false;if(V.size()>63)exit(91);A.assign(V.size(),0);for(int i=0;i<(int)V.size();i++)for(int j=0;j<i;j++)if(pc(V[i]&V[j])<=1){A[i]|=1ULL<<j;A[j]|=1ULL<<i;}return dfs((1ULL<<V.size())-1,0);}};
struct S{int b3,b4,b5;vector<LR>L;vector<M>five,F,chosen;vector<Bits>A,T;vector<vector<char>>ok;long long nodes=0,full=0,lt=0,ln=0;bool found=false;string typ;vector<M>wit;
 void build(){array<int,13>d5{},d6{};for(M m:five)for(int p=0;p<13;p++)if(m>>p&1)d5[p]++;for(int p=0;p<6;p++)d6[p]=1;ok.assign(13,vector<char>(b4+1));for(int p=0;p<13;p++)for(auto r:L)if(r.d5==d5[p]&&r.d6==d6[p]&&r.d3<=b3&&r.d4<=b4)ok[p][r.d4]=1;for(M m=0;m<(1u<<13);m++)if(pc(m)==4&&pc(m&63)<=2){bool g=1;for(M q:five)if(pc(m&q)>2){g=0;break;}if(g)F.push_back(m);}A.assign(F.size(),Bits(F.size()));T.assign(13,Bits(F.size()));for(int i=0;i<(int)F.size();i++){for(int p=0;p<13;p++)if(F[i]>>p&1)T[p].set(i);for(int j=0;j<i;j++)if(pc(F[i]&F[j])<=2){A[i].set(j);A[j].set(i);}}}
 bool reach(Bits const&C,vector<int>const&d,int dep){int left=b4-dep;if(C.count()<left)return false;for(int p=0;p<13;p++){int av=(C&T[p]).count(),hi=d[p]+min(left,av);bool y=0;for(int x=d[p];x<=hi&&x<=b4;x++)if(ok[p][x]){y=1;break;}if(!y)return false;}return true;}
 int color(Bits C){int z=0;while(!C.empty()){++z;Bits I=C;while(!I.empty()){int v=I.first();C.reset(v);I.reset(v);for(int k=0;k<(int)I.w.size();k++)I.w[k]&=~A[v].w[k];}}return z;}
 vector<M>res(){vector<char>cov(1<<13);vector<M>B={63};B.insert(B.end(),five.begin(),five.end());B.insert(B.end(),chosen.begin(),chosen.end());for(M b:B){vector<int>p;for(int i=0;i<13;i++)if(b>>i&1)p.push_back(i);for(int i=0;i<(int)p.size();i++)for(int j=i+1;j<(int)p.size();j++)for(int k=j+1;k<(int)p.size();k++)cov[(1<<p[i])|(1<<p[j])|(1<<p[k])]=1;}vector<M>R;for(M m=0;m<(1u<<13);m++)if(pc(m)==3&&!cov[m])R.push_back(m);return R;}
 bool line(){++lt;auto R=res();if((int)R.size()!=b3)exit(92);CT C;for(M f:five){if(C.run(R,{f},20)){ln+=C.nodes;typ="P5+20T";return true;}ln+=C.nodes;}if(C.run(R,{},21)){ln+=C.nodes;typ="21T";return true;}ln+=C.nodes;for(int i=0;i<b4;i++){if(C.run(R,{chosen[i]},20)){ln+=C.nodes;typ="Q+20T";return true;}ln+=C.nodes;for(int j=i+1;j<b4;j++)if(pc(chosen[i]&chosen[j])<=1){if(C.run(R,{chosen[i],chosen[j]},19)){ln+=C.nodes;typ="2Q+19T";return true;}ln+=C.nodes;for(int k=j+1;k<b4;k++)if(pc(chosen[i]&chosen[k])<=1&&pc(chosen[j]&chosen[k])<=1){if(C.run(R,{chosen[i],chosen[j],chosen[k]},18)){ln+=C.nodes;typ="3Q+18T";return true;}ln+=C.nodes;}}}return false;}
 bool dfs(Bits C,int dep,vector<int>d){++nodes;if(!reach(C,d,dep))return false;if(dep==b4){for(int p=0;p<13;p++)if(!ok[p][d[p]])return false;++full;if(line()){wit=chosen;return true;}return false;}if(color(C)<b4-dep)return false;while(!C.empty()){int v=C.first();C.reset(v);auto nd=d;for(int p=0;p<13;p++)if(F[v]>>p&1)nd[p]++;chosen.push_back(F[v]);if(dfs(C&A[v],dep+1,nd))return true;chosen.pop_back();}return false;}
 bool run(){return dfs(Bits(F.size(),true),0,vector<int>(13));}};
int erdos506_original_main(int ac,char**av){if(ac!=7)return 64;int b3=stoi(av[1]),b4=stoi(av[2]),b5=stoi(av[3]);vector<LR>L;{ifstream f(av[4]);LR r;while(f>>r.d3>>r.d4>>r.d5>>r.d6)L.push_back(r);}ifstream in(av[5]);ofstream out(av[6]);string line;int n=0,su=0;long long nodes=0,full=0,lt=0,ln=0;while(getline(in,line)){if(line.empty())continue;stringstream z(line);vector<M>five;int x;while(z>>x)five.push_back(x);S s;s.b3=b3;s.b4=b4;s.b5=b5;s.L=L;s.five=five;s.build();bool q=s.run();++n;nodes+=s.nodes;full+=s.full;lt+=s.lt;ln+=s.ln;cout<<"system="<<n<<" cand="<<s.F.size()<<" nodes="<<s.nodes<<" full="<<s.full<<" lt="<<s.lt<<" ln="<<s.ln<<" result="<<(q?s.typ:"NO")<<"\n";if(q){++su;out<<line<<"\n";}}cout<<"FINAL systems="<<n<<" survivors="<<su<<" nodes="<<nodes<<" full="<<full<<" line_tests="<<lt<<" line_nodes="<<ln<<"\n";return su?2:0;}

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
        erdos506_audit::validate_output(captured.str(), code, count, argv[6], std::stoi(argv[3]), true, false);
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
