#include <bits/stdc++.h>
using namespace std;
struct Bits2{uint64_t w[2]={0,0};};
inline bool anyB(const Bits2&b){return b.w[0]||b.w[1];}
inline int popB(const Bits2&b){return __builtin_popcountll(b.w[0])+__builtin_popcountll(b.w[1]);}
inline void clrB(Bits2&b,int v){b.w[v>>6]&=~(1ULL<<(v&63));}
inline bool hasB(const Bits2&b,int v){return (b.w[v>>6]>>(v&63))&1ULL;}
inline Bits2 andB(const Bits2&a,const Bits2&b){Bits2 c;c.w[0]=a.w[0]&b.w[0];c.w[1]=a.w[1]&b.w[1];return c;}
static const int N=15;
vector<int>D={0,3,3,12,12,21,22,25,26,37,38,41,42,48,48};
vector<array<int,6>> sixs; vector<array<int,5>> allow5;
long long total_nodes4=0,total_nodesL=0;

int i4(const array<int,4>&a,const array<int,4>&b){int z=0;for(int x:a)for(int y:b)z+=x==y;return z;}
int i3(const array<int,3>&a,const array<int,3>&b){int z=0;for(int x:a)for(int y:b)z+=x==y;return z;}
vector<int> parseCSV(const string&s){
 vector<int>a;size_t begin=0;
 while(true){
  size_t end=s.find(',',begin);
  string q=s.substr(begin,end==string::npos?string::npos:end-begin);
  if(q.empty() || any_of(q.begin(),q.end(),[](unsigned char c){return !isdigit(c);}))
   throw invalid_argument("orbit IDs must be nonempty decimal integers");
  a.push_back(stoi(q));
  if(end==string::npos)break;
  begin=end+1;
 }
 return a;
}

struct OrbitSolver{
 int t,req4;vector<int>ids,d5,target,cur,choice;set<array<int,3>>usedHigh;vector<array<int,4>>F;vector<Bits2>adj4;long long nodes4=0,nodesL=0,pack4=0;bool found=false;
 OrbitSolver(int T,vector<int>I):t(T),req4(75-3*T),ids(move(I)),d5(15),target(15),cur(15){
  for(auto S:sixs)for(auto T3:triples6(S))usedHigh.insert(T3);
  for(int id:ids){auto X=allow5[id];for(int p:X)d5[p]++;for(auto T3:triples5(X))usedHigh.insert(T3);}
  int sc=0;for(int p=0;p<15;p++){target[p]=(88-12*__builtin_popcount((unsigned)D[p])-7*d5[p])/3;sc+=target[p];}
  if(sc!=4*req4){cerr<<"cap sum mismatch t="<<t<<" got="<<sc<<" req="<<4*req4<<"\n";exit(4);}  
  for(int a=0;a<15;a++)for(int b=a+1;b<15;b++)for(int c=b+1;c<15;c++)for(int d=c+1;d<15;d++){array<int,4>B={a,b,c,d};bool ok=1;for(array<int,3>T3:vector<array<int,3>>{{a,b,c},{a,b,d},{a,c,d},{b,c,d}})if(usedHigh.count(T3)){ok=0;break;}if(ok)F.push_back(B);}adj4.assign(F.size(),{});for(int i=0;i<(int)F.size();i++)for(int j=0;j<i;j++)if(i4(F[i],F[j])<=2){adj4[i].w[j>>6]|=1ULL<<(j&63);adj4[j].w[i>>6]|=1ULL<<(i&63);}
 }
 static vector<array<int,3>> triples6(const array<int,6>&S){vector<array<int,3>>v;for(int i=0;i<6;i++)for(int j=i+1;j<6;j++)for(int k=j+1;k<6;k++)v.push_back({S[i],S[j],S[k]});return v;}
 static vector<array<int,3>> triples5(const array<int,5>&S){vector<array<int,3>>v;for(int i=0;i<5;i++)for(int j=i+1;j<5;j++)for(int k=j+1;k<5;k++)v.push_back({S[i],S[j],S[k]});return v;}
 void color4(Bits2 P,vector<int>&vs,vector<int>&cols){vs.clear();cols.clear();Bits2 U=P;int col=0;while(anyB(U)){col++;Bits2 Q=U;while(anyB(Q)){int v=Q.w[0]?__builtin_ctzll(Q.w[0]):64+__builtin_ctzll(Q.w[1]);vs.push_back(v);cols.push_back(col);clrB(U,v);clrB(Q,v);Q.w[0]&=~adj4[v].w[0];Q.w[1]&=~adj4[v].w[1];}}}
 bool degFeasible(const Bits2&P){for(int p=0;p<15;p++){int need=target[p]-cur[p];if(need<0)return false;int av=0;for(int k=0;k<2;k++){uint64_t X=P.w[k];while(X){int q=__builtin_ctzll(X);X&=X-1;int v=64*k+q;if(v>=(int)F.size())continue;for(int z:F[v])if(z==p){av++;break;}}}if(av<need)return false;}return true;}
 bool line32(){
  set<array<int,3>>used=usedHigh;for(int id:choice){auto B=F[id];for(int a=0;a<4;a++)for(int b=a+1;b<4;b++)for(int c=b+1;c<4;c++)used.insert({B[a],B[b],B[c]});}
  vector<array<int,3>>L;for(int a=0;a<15;a++)for(int b=a+1;b<15;b++)for(int c=b+1;c<15;c++){array<int,3>T3={a,b,c};if(!used.count(T3))L.push_back(T3);}int n=L.size();if(n!=35+2*t){cerr<<"res triple mismatch t="<<t<<" n="<<n<<"\n";exit(5);}if(n<32)return false;
  int W=(n+63)/64;vector<vector<uint64_t>>adj(n,vector<uint64_t>(W));for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(i3(L[i],L[j])<=1){adj[i][j>>6]|=1ULL<<(j&63);adj[j][i>>6]|=1ULL<<(i&63);}
  function<bool(vector<uint64_t>,int)>dfs=[&](vector<uint64_t>P,int dep){nodesL++;int pc=0;for(auto x:P)pc+=__builtin_popcountll(x);if(dep+pc<32)return false;if(dep>=32)return true;vector<int>vs,cols;vector<uint64_t>U=P;int col=0;auto any=[&](const vector<uint64_t>&X){for(auto z:X)if(z)return true;return false;};while(any(U)){col++;vector<uint64_t>Q=U;while(any(Q)){int v=-1;for(int k=0;k<W;k++)if(Q[k]){v=64*k+__builtin_ctzll(Q[k]);break;}vs.push_back(v);cols.push_back(col);U[v>>6]&=~(1ULL<<(v&63));Q[v>>6]&=~(1ULL<<(v&63));for(int k=0;k<W;k++)Q[k]&=~adj[v][k];}}for(int ii=(int)vs.size()-1;ii>=0;--ii){if(dep+cols[ii]<32)return false;int v=vs[ii];if(!(P[v>>6]>>(v&63)&1ULL))continue;P[v>>6]&=~(1ULL<<(v&63));vector<uint64_t>Q(W);for(int k=0;k<W;k++)Q[k]=P[k]&adj[v][k];if(dfs(Q,dep+1))return true;}return false;};
  vector<uint64_t>P(W,~0ULL);if(n%64)P.back()=(1ULL<<(n%64))-1;return dfs(P,0);
 }
 void leaf(){pack4++;if(line32())found=true;}
 void dfs4(Bits2 P,int dep){if(found)return;nodes4++;int rem=req4-dep;if(rem==0){for(int p=0;p<15;p++)if(cur[p]!=target[p])return;leaf();return;}if(popB(P)<rem||!degFeasible(P))return;vector<int>vs,cols;color4(P,vs,cols);for(int ii=(int)vs.size()-1;ii>=0;--ii){if(dep+cols[ii]<req4)return;int v=vs[ii];if(!hasB(P,v))continue;clrB(P,v);bool ok=1;for(int p:F[v])if(cur[p]>=target[p]){ok=0;break;}if(!ok)continue;for(int p:F[v])cur[p]++;choice.push_back(v);dfs4(andB(P,adj4[v]),dep+1);choice.pop_back();for(int p:F[v])cur[p]--;if(found)return;}}
 void solve(){Bits2 P;for(int i=0;i<(int)F.size();i++)P.w[i>>6]|=1ULL<<(i&63);dfs4(P,0);total_nodes4+=nodes4;total_nodesL+=nodesL;}
};
int main(){for(int j=0;j<6;j++){array<int,6>S{};int z=0;for(int p=0;p<15;p++)if((D[p]>>j)&1)S[z++]=p;if(z!=6)return 2;sixs.push_back(S);}for(int a=0;a<15;a++)for(int b=a+1;b<15;b++)for(int c=b+1;c<15;c++)for(int d=c+1;d<15;d++)for(int e=d+1;e<15;e++){array<int,5>X={a,b,c,d,e};bool ok=1;for(int j=0;j<6;j++){int z=0;for(int p:X)z+=(D[p]>>j)&1;if(z>2){ok=0;break;}}if(ok)allow5.push_back(X);}cout<<"allow5="<<allow5.size()<<"\n";
 auto st=chrono::steady_clock::now();
 int total_orbits=0;
 const map<int,int> expected_orbits={{17,1},{16,2},{15,1},{14,9}};
 for(int t=17;t>=14;t--){
  const string path="./h6_D0_t"+to_string(t)+"_orbit_reps.txt";
  ifstream f(path);
  if(!f){cerr<<"ERROR: cannot open required orbit file "<<path<<"\n";return 6;}
  string s;int oi=0;set<vector<int>> seen;
  while(getline(f,s)){
   if(s.empty())continue;
   vector<int> ids;
   try{ids=parseCSV(s);}catch(const exception& e){cerr<<"ERROR: malformed orbit row in "<<path<<": "<<e.what()<<"\n";return 6;}
   set<int> unique_ids(ids.begin(),ids.end());
   if((int)ids.size()!=t || unique_ids.size()!=ids.size() ||
      any_of(ids.begin(),ids.end(),[&](int id){return id<0 || id>=(int)allow5.size();})){
    cerr<<"ERROR: invalid orbit family in "<<path<<"\n";return 6;
   }
   vector<int> key(ids);sort(key.begin(),key.end());
   if(!seen.insert(key).second || oi>=expected_orbits.at(t)){
    cerr<<"ERROR: duplicate or excess orbit row in "<<path<<"\n";return 6;
   }
   OrbitSolver z(t,ids);z.solve();
   cout<<"t="<<t<<" orbit="<<oi++<<" candidate4="<<z.F.size()<<" exact4pack="<<z.pack4<<" nodes4="<<z.nodes4<<" nodesL="<<z.nodesL<<" line32="<<(z.found?1:0)<<"\n";
   if(z.found){cout<<"SURVIVOR\n";return 1;}
  }
  if(f.bad() || oi!=expected_orbits.at(t)){
   cerr<<"ERROR: incomplete orbit file "<<path<<", expected "<<expected_orbits.at(t)<<", read "<<oi<<"\n";return 6;
  }
  total_orbits+=oi;
 }
 if(total_orbits!=13){cerr<<"ERROR: expected all 13 orbit terminals\n";return 6;}
 double sec=chrono::duration<double>(chrono::steady_clock::now()-st).count();cout<<"total_nodes4="<<total_nodes4<<" total_nodesL="<<total_nodesL<<" elapsed="<<fixed<<setprecision(3)<<sec<<"\n";cout<<"Erdos 506 h6 D0 all 13 five-family orbit terminals: PASSED\n";}
