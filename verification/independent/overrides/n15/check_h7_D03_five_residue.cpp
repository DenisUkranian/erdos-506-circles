#include <bits/stdc++.h>
using namespace std;
struct Bits{uint64_t w[4]={0,0,0,0};};
inline Bits AND(const Bits&a,const Bits&b){Bits c;for(int i=0;i<4;i++)c.w[i]=a.w[i]&b.w[i];return c;}
inline void clr(Bits&b,int v){b.w[v>>6]&=~(1ULL<<(v&63));}
inline bool has(const Bits&b,int v){return (b.w[v>>6]>>(v&63))&1ULL;}
inline bool empty(const Bits&b){return !(b.w[0]|b.w[1]|b.w[2]|b.w[3]);}
inline int pop(const Bits&b){return __builtin_popcountll(b.w[0])+__builtin_popcountll(b.w[1])+__builtin_popcountll(b.w[2])+__builtin_popcountll(b.w[3]);}
vector<array<int,5>> bl; vector<Bits> adj; int cntp[15],cap5[15],target,slackcap; long long nodes;
int residueLB(int rem){int s=0;for(int p=0;p<15;p++){int best=3;for(int u=0;u<=rem&&cntp[p]+u<=cap5[p];u++)best=min(best,(1-(cntp[p]+u)%3+3)%3);s+=best;}return s;}
void colorOrder(Bits P,vector<int>&vs,vector<int>&cols){vs.clear();cols.clear();Bits U=P;int col=0;while(!empty(U)){col++;Bits Q=U;while(!empty(Q)){int v=-1;for(int k=0;k<4;k++)if(Q.w[k]){v=64*k+__builtin_ctzll(Q.w[k]);break;}vs.push_back(v);cols.push_back(col);clr(U,v);clr(Q,v);for(int k=0;k<4;k++)Q.w[k]&=~adj[v].w[k];}}}
bool dfs(Bits P,int depth){nodes++;int rem=target-depth;if(rem==0){int sl=0;for(int p=0;p<15;p++)sl+=(1-cntp[p]%3+3)%3;return sl<=slackcap;}if(pop(P)<rem||residueLB(rem)>slackcap)return false;vector<int>vs,cols;colorOrder(P,vs,cols);for(int ii=(int)vs.size()-1;ii>=0;--ii){if(depth+cols[ii]<target)return false;int v=vs[ii];if(!has(P,v))continue;clr(P,v);bool ok=1;for(int p:bl[v])if(cntp[p]+1>cap5[p]){ok=0;break;}if(!ok)continue;for(int p:bl[v])cntp[p]++;Bits Q=AND(P,adj[v]);if(dfs(Q,depth+1))return true;for(int p:bl[v])cntp[p]--;}return false;}
// The fixed finite domain has an explicit number of canonical support records.
// Missing/truncated files must never become a vacuous successful proof.
vector<vector<int>> readrecs(const string& fn, size_t expected, int h, int defect) {
    ifstream f(fn, ios::binary | ios::ate);
    if (!f) throw runtime_error("cannot open support file: " + fn);
    const streamoff length = f.tellg();
    if (length < 0) throw runtime_error("cannot determine support file size: " + fn);
    if (length % 16 != 0) throw runtime_error("truncated support record: " + fn);
    if (length != static_cast<streamoff>(16 * expected))
        throw runtime_error("wrong support record count: " + fn);
    f.seekg(0);
    if (!f) throw runtime_error("cannot seek support file: " + fn);
    vector<vector<int>> result;
    set<vector<int>> seen;
    for (size_t record = 0; record < expected; ++record) {
        unsigned char raw[16];
        if (!f.read(reinterpret_cast<char*>(raw), sizeof raw))
            throw runtime_error("failed to read complete support record: " + fn);
        if (raw[15] != '\n') throw runtime_error("bad support record terminator: " + fn);
        vector<int> row(15);
        for (int p = 0; p < 15; ++p) {
            row[p] = raw[p];
            if (row[p] >= (1 << h)) throw runtime_error("out-of-range support mask: " + fn);
        }
        if (!is_sorted(row.begin(), row.end()))
            throw runtime_error("noncanonical support point order: " + fn);
        if (!seen.insert(row).second) throw runtime_error("duplicate support record: " + fn);
        int total_defect = 0;
        for (int i = 0; i < h; ++i) {
            int size = 0;
            for (int mask : row) size += (mask >> i) & 1;
            if (size != 6) throw runtime_error("support circle does not have six points: " + fn);
            for (int j = 0; j < i; ++j) {
                int overlap = 0;
                for (int mask : row) overlap += ((mask >> i) & 1) && ((mask >> j) & 1);
                if (overlap > 2) throw runtime_error("support pair intersection exceeds two: " + fn);
                total_defect += 2 - overlap;
            }
        }
        if (total_defect != defect) throw runtime_error("wrong support intersection defect: " + fn);
        result.push_back(move(row));
    }
    if (f.peek() != char_traits<char>::eof() || f.bad())
        throw runtime_error("unexpected support file tail or read error: " + fn);
    return result;
}

void check(const string&tag,const string&fn,size_t expected,int defect){auto R=readrecs(fn,expected,7,defect);int surv=0,oi=0;long long total=0;for(auto&dual:R){bl.clear();for(int a=0;a<15;a++)for(int b=a+1;b<15;b++)for(int c=b+1;c<15;c++)for(int d=c+1;d<15;d++)for(int e=d+1;e<15;e++){array<int,5>q={a,b,c,d,e};bool ok=1;for(int j=0;j<7;j++){int z=0;for(int p:q)z+=(dual[p]>>j)&1;if(z>2){ok=0;break;}}if(ok)bl.push_back(q);}int n=bl.size();if(n>256)throw runtime_error("five-block candidate count exceeds bitset capacity");adj.assign(n,{});for(int i=0;i<n;i++)for(int j=0;j<i;j++){int z=0;for(int x:bl[i])for(int y:bl[j])z+=x==y;if(z<=2){adj[i].w[j>>6]|=1ULL<<(j&63);adj[j].w[i>>6]|=1ULL<<(i&63);}}
 for(int p=0;p<15;p++)cap5[p]=(88-12*__builtin_popcount((unsigned)dual[p]))/7;
 vector<int>feas;for(int t=12;t<=22;t++){target=t;slackcap=t-12;memset(cntp,0,sizeof(cntp));nodes=0;Bits P;for(int i=0;i<n;i++)P.w[i>>6]|=1ULL<<(i&63);bool yes=dfs(P,0);total+=nodes;if(yes)feas.push_back(t);}if(!feas.empty()){surv++;cout<<tag<<" orbit="<<oi<<" allow5="<<n<<" feasible=";for(int t:feas)cout<<t<<",";cout<<"\n";}oi++;}cout<<tag<<" orbits="<<R.size()<<" residue_survivors="<<surv<<" nodes="<<total<<"\n";if(surv!=0)throw runtime_error("residue survivors found: "+tag);}
int main() {
    try {
        const vector<vector<size_t>> expected = {{0,6,5,0,4}, {22,6}, {76,8}, {63}};
        for (int defect = 0; defect <= 3; ++defect) {
            for (size_t profile = 0; profile < expected[defect].size(); ++profile) {
                const string tag = "D" + to_string(defect) + "p" + to_string(profile);
                const string file = "./h7_D" + to_string(defect) + "_profile" + to_string(profile) + "_orbits.bin";
                check(tag, file, expected[defect][profile], defect);
            }
        }
        cout << "n=15 h7 D0-D3 strict residue verification: PASSED\n";
        return 0;
    } catch (const exception& error) {
        cerr << "ERROR: " << error.what() << "\n";
        return 2;
    }
}
