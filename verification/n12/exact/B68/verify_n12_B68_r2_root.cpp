// HISTORICAL NONCERTIFYING IMPLEMENTATION. Fixed initial wire order is not a universal exclusion.
// The supported proof path is run_full.sh / verify_restored_melchior.py.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <unordered_set>
#include <vector>
using namespace std; using M=uint16_t; using U=uint64_t;
static int pc(M x){return popcount(x);} 
struct Bits{vector<U>w;Bits(){}Bits(int n,bool f=false):w((n+63)/64,f?~0ULL:0ULL){if(f&&n%64)w.back()=(1ULL<<(n%64))-1;}void set(int i){w[i>>6]|=1ULL<<(i&63);}void reset(int i){w[i>>6]&=~(1ULL<<(i&63));}bool empty()const{for(U x:w)if(x)return false;return true;}int first()const{for(int i=0;i<(int)w.size();i++)if(w[i])return 64*i+countr_zero(w[i]);return-1;}int count()const{int z=0;for(U x:w)z+=popcount(x);return z;}Bits operator&(Bits const&o)const{Bits z;z.w.resize(w.size());for(int i=0;i<(int)w.size();i++)z.w[i]=w[i]&o.w[i];return z;}};
struct Allow{static constexpr int N=11;struct K{U p;uint32_t r;bool operator==(K const&o)const{return p==o.p&&r==o.r;}};struct KH{size_t operator()(K const&k)const{return k.p*11995408973635179863ULL^uint64_t(k.r)*0x9e3779b97f4a7c15ULL;}};vector<uint16_t>ev;vector<uint8_t>sz;unordered_set<K,KH>dead;U nodes=0;U pack(array<uint8_t,N>const&p){U x=0;for(int i=0;i<N;i++)x|=U(p[i])<<(4*i);return x;}bool fire(array<uint8_t,N>const&p,uint16_t m,int&l){int mn=N,mx=-1;for(int i=0;i<N;i++)if(m>>p[i]&1){mn=min(mn,i);mx=max(mx,i);}if(mx-mn+1!=pc(m))return false;for(int i=mn+1;i<=mx;i++)if(p[i-1]>p[i])return false;l=mn;return true;}bool dfs(array<uint8_t,N>&p,uint32_t rem){++nodes;if(!rem){for(int i=0;i<N;i++)if(p[i]!=N-1-i)return false;return true;}K k{pack(p),rem};if(dead.count(k))return false;for(int i=0;i<(int)ev.size();i++)if(rem>>i&1){int l;if(fire(p,ev[i],l)){reverse(p.begin()+l,p.begin()+l+sz[i]);if(dfs(p,rem^(1u<<i)))return true;reverse(p.begin()+l,p.begin()+l+sz[i]);}}dead.insert(k);return false;}bool run(vector<uint16_t> tri){array<array<char,N>,N>cov{};for(auto m:tri){ev.push_back(m);sz.push_back(3);for(int a=0;a<N;a++)if(m>>a&1)for(int b=0;b<a;b++)if(m>>b&1){if(cov[a][b]++)return false;}}for(int a=0;a<N;a++)for(int b=0;b<a;b++)if(!cov[a][b]){ev.push_back((1u<<a)|(1u<<b));sz.push_back(2);}if(ev.size()!=23)return false;array<uint8_t,N>p{};for(int i=0;i<N;i++)p[i]=i;return dfs(p,(1u<<23)-1);} };
vector<M>B;vector<Bits>A;vector<int>cur;U enumNodes=0,leaves=0,allowNodes=0;bool survivor=false;
void leaf(){++leaves;vector<uint16_t>tri;for(int i:cur)tri.push_back(B[i]);Allow s;bool ok=s.run(tri);allowNodes+=s.nodes;if(ok)survivor=true;}
void dfs(Bits C){++enumNodes;int dep=cur.size();if(dep==16){leaf();return;}if(dep+C.count()<16)return;Bits un=C;vector<int>ord,col;int cc=0;while(!un.empty()){++cc;Bits ind=un;while(!ind.empty()){int v=ind.first();un.reset(v);ind.reset(v);for(int k=0;k<(int)ind.w.size();k++)ind.w[k]&=~A[v].w[k];ord.push_back(v);col.push_back(cc);}}for(int i=(int)ord.size()-1;i>=0;i--){if(dep+col[i]<16)return;int v=ord[i];cur.push_back(v);dfs(C&A[v]);cur.pop_back();C.reset(v);if(survivor)return;}}
int historical_noncertifying_main(){
 // Self-test: an explicit allowable local type (7 doubles,16 triples).
 vector<uint16_t> yes={7,1792,112,73,1168,1057,1034,162,1092,529,274,552,644,292,448,28}; Allow t; if(!t.run(yes)){cerr<<"self-test failed\n";return 9;}
 M H1=(1u<<6)-1,H2=3u|(1u<<6)|(1u<<7)|(1u<<8)|(1u<<9);
 // Root at outside point 10; the 11 wires are the other selected points, relabel 11->10.
 for(M q=0;q<(1u<<12);q++)if(pc(q)==3&&!(q>>10&1)&&pc(q&H1)<=2&&pc(q&H2)<=2){M z=0;for(int p=0;p<12;p++)if(p!=10&&(q>>p&1))z|=M(1u<<(p<10?p:10));B.push_back(z);}
 A.assign(B.size(),Bits(B.size()));for(int i=0;i<(int)B.size();i++)for(int j=0;j<i;j++)if(pc(B[i]&B[j])<=1){A[i].set(j);A[j].set(i);}dfs(Bits(B.size(),true));
 cout<<"N12_B68_R2_ROOT=PASSED candidates="<<B.size()<<" stars="<<leaves<<" allowable=0 enumNodes="<<enumNodes<<" allowNodes="<<allowNodes<<"\n";
 if(B.size()!=125||leaves!=50400||survivor)return 2;return 0;
}

int main() {
  std::cerr << "NONCERTIFYING_LEGACY_ENGINE: fixed initial wire order does not prove nonexistence; run run_full.sh for the restored-Melchior proof.\n";
  return 64;
}
