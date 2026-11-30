
#include <bits/stdc++.h>
using namespace std;
struct Key{uint64_t p; uint32_t r; bool operator==(Key const&o)const{return p==o.p&&r==o.r;}};
struct KH{size_t operator()(Key const&k)const{return size_t(k.p*11995408973635179863ULL ^ (uint64_t(k.r)*0x9e3779b97f4a7c15ULL));}};
struct Solver {
 int n; uint64_t nodes=0; unordered_set<Key,KH> dead; vector<pair<int,int>> wit;
 uint64_t pack(vector<uint8_t> const&p) const {uint64_t x=0;for(int i=0;i<n;i++)x|=uint64_t(p[i])<<(4*i);return x;}
 uint64_t canon(vector<uint8_t> const&p) const {
   uint64_t a=pack(p),b=0;
   for(int i=0;i<n;i++) b|=uint64_t(n-1-p[n-1-i])<<(4*i);
   return min(a,b);
 }
 uint32_t prem(array<int,6> const&r) const {uint32_t x=0;for(int z=2;z<=5;z++)x|=uint32_t(r[z])<<(6*(z-2));return x;}
 bool degree_feasible(vector<uint8_t> const&p,array<int,6> const&r) const {
   bool ach[12]={}; ach[0]=1;
   // For one wire, it can participate at most once in each global event, contribution z-1.
   for(int z=2;z<=5;z++) for(int c=0;c<r[z];c++)
     for(int s=n-1-(z-1);s>=0;s--) if(ach[s]) ach[s+z-1]=1;
   for(int i=0;i<n;i++){
     int d=0;
     for(int j=0;j<n;j++) if(i!=j && ((i<j)==(p[i]<p[j]))) d++;
     if(!ach[d]) return false;
   }
   return true;
 }
 bool dfs(vector<uint8_t>&p,array<int,6>&r,int inv){
   ++nodes;
   int left=0;for(int z=2;z<=5;z++)left+=r[z]*z*(z-1)/2;
   if(left==0) return inv==n*(n-1)/2;
   Key key{canon(p),prem(r)};
   if(dead.find(key)!=dead.end())return false;
   if(!degree_feasible(p,r)){dead.insert(key);return false;}
   struct Move{int l,z,score;};
   vector<Move> mv;
   for(int z=5;z>=2;z--)if(r[z])for(int l=0;l+z<=n;l++){
     bool inc=true;for(int i=l+1;i<l+z;i++)if(p[i-1]>p[i]){inc=false;break;}
     if(!inc)continue;
     reverse(p.begin()+l,p.begin()+l+z);
     int forced=0,mob=0,asc=0;
     for(int q=0;q<n-1;q++)asc+=(p[q]<p[q+1]);
     for(int zz=2;zz<=5;zz++)if(r[zz]-(zz==z)>0){
       int av=0;for(int ll=0;ll+zz<=n;ll++){bool ii=true;for(int j=ll+1;j<ll+zz;j++)if(p[j-1]>p[j]){ii=false;break;}av+=ii;}
       if(!av)forced=1;
       mob+=min(av,8)*(zz-1);
     }
     reverse(p.begin()+l,p.begin()+l+z);
     int score=forced*100000+asc*50-mob*7-z*5+abs(2*l+z-n);
     mv.push_back({l,z,score});
   }
   sort(mv.begin(),mv.end(),[](auto const&a,auto const&b){if(a.score!=b.score)return a.score<b.score;if(a.z!=b.z)return a.z>b.z;return a.l<b.l;});
   for(auto m:mv){
     reverse(p.begin()+m.l,p.begin()+m.l+m.z);--r[m.z];wit.push_back({m.l,m.z});
     if(dfs(p,r,inv+m.z*(m.z-1)/2))return true;
     wit.pop_back();++r[m.z];reverse(p.begin()+m.l,p.begin()+m.l+m.z);
   }
   dead.insert(key);return false;
 }
};
int main(int argc,char**argv){
 if(argc!=7){cerr<<"usage n groups r2 r3 r4 r5\n";return 64;}
 Solver s;s.n=stoi(argv[1]);
 string x=argv[2],cur;vector<int>g;
 for(char c:x){if(c==','){if(!cur.empty()){g.push_back(stoi(cur));cur.clear();}}else cur.push_back(c);}
 if(!cur.empty())g.push_back(stoi(cur));
 vector<uint8_t>p(s.n);int pos=0,lab=0,inv=0;
 for(int z:g){for(int j=0;j<z;j++)p[pos+j]=lab+z-1-j;pos+=z;lab+=z;inv+=z*(z-1)/2;}
 if(pos!=s.n)return 65;
 array<int,6>r{};for(int z=2;z<=5;z++)r[z]=stoi(argv[z+1]);
 int chk=inv;for(int z=2;z<=5;z++)chk+=r[z]*z*(z-1)/2;
 if(chk!=s.n*(s.n-1)/2){cerr<<"bad total "<<chk<<"\n";return 66;}
 auto st=chrono::steady_clock::now();bool ok=s.dfs(p,r,inv);
 double sec=chrono::duration<double>(chrono::steady_clock::now()-st).count();
 cout<<(ok?"YES":"NO")<<" nodes="<<s.nodes<<" dead="<<s.dead.size()<<" sec="<<sec<<"\n";
 if(ok){for(auto [l,z]:s.wit)cout<<l<<":"<<z<<" ";cout<<"\n";}
 return ok?0:1;
}
