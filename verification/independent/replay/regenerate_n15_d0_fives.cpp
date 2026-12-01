// Fresh exhaustive D=0 five-family enumeration, independent of retained families.
// Admissibility conditions are those in proof_text/27_n15_m6_h7_h6_defect_terminals.
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
struct Bits { array<uint64_t,4> a{}; };
bool any(const Bits& b){return b.a[0]|b.a[1]|b.a[2]|b.a[3];}
int count(const Bits& b){int n=0;for(auto x:b.a)n+=__builtin_popcountll(x);return n;}
void remove(Bits& b,int v){b.a[v/64]&=~(uint64_t(1)<<(v%64));}
int first(const Bits& b){for(int i=0;i<4;i++)if(b.a[i])return 64*i+__builtin_ctzll(b.a[i]);throw runtime_error("empty bitset");}
Bits meet(const Bits& a,const Bits& b){Bits c;for(int i=0;i<4;i++)c.a[i]=a.a[i]&b.a[i];return c;}
struct Search {
 array<int,15> dual{},degree{},cap{};
 vector<array<int,5>> blocks;
 vector<uint16_t> masks;
 vector<Bits> adjacent;
 array<Bits,15> containing{};
 vector<int> chosen;
 long long nodes=0,solutions=0;
 int target=0,slack=0;
 bool first_only=false;
 ofstream* output=nullptr;
 Search(array<int,15> d):dual(d){
  for(int p=0;p<15;p++)cap[p]=(88-12*__builtin_popcount(unsigned(dual[p])))/7;
  for(int a=0;a<15;a++)for(int b=a+1;b<15;b++)for(int c=b+1;c<15;c++)for(int e=c+1;e<15;e++)for(int f=e+1;f<15;f++){
   array<int,5> s={a,b,c,e,f};bool good=true;
   for(int j=0;j<6;j++){int n=0;for(int p:s)n+=(dual[p]>>j)&1;if(n>2)good=false;}
   if(good){blocks.push_back(s);uint16_t m=0;for(int p:s)m|=uint16_t(1)<<p;masks.push_back(m);}
  }
  if(blocks.size()>256)throw runtime_error("candidate count exceeds checked bitset capacity");
  adjacent.resize(blocks.size());
  for(int i=0;i<int(blocks.size());i++){
   for(int p:blocks[i])containing[p].a[i/64]|=uint64_t(1)<<(i%64);
   for(int j=0;j<i;j++)if(__builtin_popcount(unsigned(masks[i]&masks[j]))<=2){
    adjacent[i].a[j/64]|=uint64_t(1)<<(j%64);adjacent[j].a[i/64]|=uint64_t(1)<<(i%64);
   }
  }
 }
 void color(Bits p,vector<int>& order,vector<int>& bound){
  int k=0;
  while(any(p)){k++;Bits color_class=p;while(any(color_class)){
   int v=first(color_class);order.push_back(v);bound.push_back(k);remove(p,v);remove(color_class,v);
   for(int w=0;w<4;w++)color_class.a[w]&=~adjacent[v].a[w];
  }}
 }
 bool residue_possible(const Bits& p,int rem){
  int lb=0;
  for(int v=0;v<15;v++){
   int upper=min(rem,cap[v]-degree[v]);
   if(upper<0)return false;
   // With at least three possible degree values every residue is attainable.
   if(upper>=2)continue;
   int available=count(meet(p,containing[v]));upper=min(upper,available);
   int best=3;for(int add=0;add<=upper;add++)best=min(best,(16-degree[v]-add)%3);
   lb+=best;if(lb>slack)return false;
  }
  return true;
 }
 bool dfs(Bits candidates,int depth){
  nodes++;int rem=target-depth;
  if(rem==0){
   int sum=0;for(int d:degree)sum+=(16-d)%3;
   if(sum>slack)return false;
   solutions++;
   if(output){vector<int> ids=chosen;sort(ids.begin(),ids.end());for(size_t i=0;i<ids.size();i++)*output<<(i?",":"")<<ids[i];*output<<'\n';}
   return first_only;
  }
  if(count(candidates)<rem || !residue_possible(candidates,rem))return false;
  vector<int> order,bound;order.reserve(blocks.size());bound.reserve(blocks.size());color(candidates,order,bound);
  for(int i=int(order.size())-1;i>=0;i--){
   if(depth+bound[i]<target)return false;
   int v=order[i];remove(candidates,v);
   bool possible=true;for(int p:blocks[v])if(degree[p]>=cap[p])possible=false;
   if(!possible)continue;
   for(int p:blocks[v])degree[p]++;chosen.push_back(v);
   bool stop=dfs(meet(candidates,adjacent[v]),depth+1);
   chosen.pop_back();for(int p:blocks[v])degree[p]--;
   if(stop)return true;
  }
  return false;
 }
 long long run(int t,int budget,bool only_one,ofstream* out=nullptr){
  target=t;slack=budget;first_only=only_one;output=out;nodes=solutions=0;degree.fill(0);chosen.clear();
  Bits all;for(int i=0;i<int(blocks.size());i++)all.a[i/64]|=uint64_t(1)<<(i%64);
  dfs(all,0);return solutions;
 }
};
int main(int argc,char**argv){try{
 if(argc!=3)throw runtime_error("usage: regenerate SUPPORT_DIR OUTPUT_DIR");
 filesystem::path input=argv[1],output=argv[2];filesystem::create_directories(output);
 const array<int,15> cube={0,3,3,12,12,21,22,25,26,37,38,41,42,48,48};
 const array<int,6> expected={0,1,1,5,1,6};
 int supports=0,cube_seen=0;
 for(int profile=0;profile<6;profile++){
  auto file=input/("h6_D0_profile"+to_string(profile)+"_orbits.bin");ifstream f(file,ios::binary);
  if(!f)throw runtime_error("missing support file "+file.string());
  vector<unsigned char> bytes((istreambuf_iterator<char>(f)),istreambuf_iterator<char>());
  if(bytes.size()!=16*expected[profile])throw runtime_error("wrong support file length");
  for(int orbit=0;orbit<expected[profile];orbit++){
   array<int,15>d;copy_n(bytes.begin()+16*orbit,15,d.begin());
   if(bytes[16*orbit+15]!=10)throw runtime_error("bad support terminator");
   supports++;bool is_cube=d==cube;if(is_cube)cube_seen++;
   Search s(d);int upper=24;
   auto start=chrono::steady_clock::now();
   // First compute a capacity-constrained clique upper bound without residues.
   for(;upper>=12;upper--){if(s.run(upper,1000,true))break;}
   cout<<"SUPPORT profile="<<profile<<" orbit="<<orbit<<" candidates="<<s.blocks.size()<<" max_family="<<upper<<endl;
   for(int t=12;t<=upper;t++){
    auto ts=chrono::steady_clock::now();
    ofstream out;
    if(is_cube){out.open(output/("fresh_cube_t"+to_string(t)+".csv"));if(!out)throw runtime_error("cannot create output");}
    auto count=s.run(t,t-12,!is_cube,is_cube?&out:nullptr);
    if(is_cube){
     out.flush();if(!out)throw runtime_error("failed to flush family output");
     out.close();if(!out)throw runtime_error("failed to close family output");
    }
    cout<<"CENSUS profile="<<profile<<" orbit="<<orbit<<" t="<<t<<" count="<<count<<" nodes="<<s.nodes<<" seconds="<<chrono::duration<double>(chrono::steady_clock::now()-ts).count()<<endl;
    if(count && !is_cube)throw runtime_error("unexpected residue-feasible non-cube support");
   }
   cout<<"SUPPORT_DONE seconds="<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
  }
 }
 if(supports!=14 || cube_seen!=1)throw runtime_error("incomplete support census");
 cout<<"N15_D0_FRESH_FIVE_FAMILY_ENUMERATION=PASSED supports="<<supports<<endl;
 return 0;
 }catch(const exception&e){cerr<<"ERROR "<<e.what()<<endl;return 2;}}
