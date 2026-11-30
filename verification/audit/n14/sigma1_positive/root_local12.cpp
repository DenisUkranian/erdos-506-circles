#include <bits/stdc++.h>
using namespace std;
constexpr int N = 12;
using Perm = array<uint8_t, N>;
using Counts = array<int, 7>;
struct Key { uint64_t permutation, counts; bool operator==(const Key& b) const {
    return permutation == b.permutation && counts == b.counts;
}};
struct Hash { size_t operator()(const Key& x) const {
    return x.permutation * 11995408973635179863ULL ^ x.counts * 0x9e3779b97f4a7c15ULL;
}};

struct Solver {
    unordered_set<Key, Hash> dead;
    vector<pair<int,int>> witness;
    uint64_t nodes = 0;
    bool timed = false;
    double limit_seconds;
    chrono::steady_clock::time_point started = chrono::steady_clock::now();
    explicit Solver(double limit) : limit_seconds(limit) {}
    uint64_t pack(const Perm& p) const {
        uint64_t value = 0;
        for (int i=0;i<N;++i) value |= uint64_t(p[i]) << (4*i);
        return value;
    }
    uint64_t canonical(const Perm& p) const {
        Perm reflected{};
        for (int i=0;i<N;++i) reflected[i] = N-1-p[N-1-i];
        return min(pack(p), pack(reflected));
    }
    uint64_t pack_counts(const Counts& c) const {
        uint64_t value = 0;
        for (int k=2;k<=6;++k) value |= uint64_t(c[k]) << (7*(k-2));
        return value;
    }
    bool feasible_degrees(const Perm& p, const Counts& c) const {
        array<bool,N> attainable{}; attainable[0] = true;
        for (int k=2;k<=6;++k) for (int occurrence=0;occurrence<c[k];++occurrence)
            for (int value=N-k;value>=0;--value)
                if (attainable[value]) attainable[value+k-1] = true;
        for (int i=0;i<N;++i) {
            int remaining = 0;
            for (int j=0;j<N;++j)
                if (i!=j && ((i<j)==(p[i]<p[j]))) ++remaining;
            if (!attainable[remaining]) return false;
        }
        return true;
    }
    bool dfs(Perm& p, Counts& c) {
        ++nodes;
        if (limit_seconds>0 && (nodes&4095)==0 &&
            chrono::duration<double>(chrono::steady_clock::now()-started).count()>limit_seconds) {
            timed = true; return false;
        }
        int events = 0;
        for (int k=2;k<=6;++k) events += c[k];
        if (!events) {
            for (int i=0;i<N;++i) if (p[i]!=N-1-i) return false;
            return true;
        }
        Key key{canonical(p), pack_counts(c)};
        if (dead.count(key)) return false;
        if (!feasible_degrees(p,c)) { dead.insert(key); return false; }
        struct Move {int start,size,score;};
        vector<Move> moves;
        for (int k=6;k>=2;--k) if (c[k]) for (int left=0;left+k<=N;++left) {
            bool increasing = true;
            for (int i=left+1;i<left+k;++i) if (p[i-1]>=p[i]) {increasing=false;break;}
            if (!increasing) continue;
            reverse(p.begin()+left,p.begin()+left+k);
            int ascents=0,mobility=0,unavailable=0;
            for (int i=0;i<N-1;++i) ascents += p[i]<p[i+1];
            for (int z=2;z<=6;++z) if (c[z]-(z==k)>0) {
                int count=0;
                for (int first=0;first+z<=N;++first) {
                    bool inc=true;
                    for(int i=first+1;i<first+z;++i) if(p[i-1]>=p[i]) {inc=false;break;}
                    count += inc;
                }
                if (!count) unavailable=1;
                mobility += min(count,8)*(z-1);
            }
            reverse(p.begin()+left,p.begin()+left+k);
            moves.push_back({left,k,unavailable*100000+ascents*50-mobility*7-k*5+abs(2*left+k-N)});
        }
        sort(moves.begin(),moves.end(),[](const Move& a,const Move& b){
            if(a.score!=b.score)return a.score<b.score;
            if(a.size!=b.size)return a.size>b.size;
            return a.start<b.start;
        });
        for (auto move:moves) {
            reverse(p.begin()+move.start,p.begin()+move.start+move.size);
            --c[move.size];witness.emplace_back(move.start,move.size);
            if (dfs(p,c)) return true;
            witness.pop_back();++c[move.size];
            reverse(p.begin()+move.start,p.begin()+move.start+move.size);
            if (timed) return false;
        }
        dead.insert(key);return false;
    }
};

vector<int> canonical_cycle(const vector<int>& sequence) {
    vector<int> best=sequence;
    for(int orientation=0;orientation<2;++orientation) {
        vector<int> p=sequence;
        if(orientation) reverse(p.begin(),p.end());
        for(size_t cut=0;cut<p.size();++cut) {
            vector<int> rotated;
            rotated.insert(rotated.end(),p.begin()+cut,p.end());
            rotated.insert(rotated.end(),p.begin(),p.begin()+cut);
            best=min(best,rotated);
        }
    }
    return best;
}

vector<vector<int>> cyclic_orders(const Counts& a) {
    vector<int> sequence;
    for(int k=2;k<=6;++k) for(int i=0;i<a[k];++i) sequence.push_back(k-1);
    set<vector<int>> representatives;
    do { representatives.insert(canonical_cycle(sequence)); }
    while(next_permutation(sequence.begin(),sequence.end()));
    return vector<vector<int>>(representatives.begin(),representatives.end());
}

template<class T> void json_array(const T& values) {
    cout<<'[';bool first=true;
    for(auto value:values){if(!first)cout<<',';first=false;cout<<int(value);}
    cout<<']';
}

int main(int argc,char**argv) {
    if(argc!=12){cerr<<"usage: t2 t3 t4 t5 t6 a2 a3 a4 a5 a6 seconds (0=unlimited)\n";return 64;}
    Counts t{},a{},residual{};
    for(int k=2;k<=6;++k){t[k]=stoi(argv[k-1]);a[k]=stoi(argv[k+4]);}
    int root_pairs=0,initial_inversions=0,finite_pairs=0,total_pairs=0;
    for(int k=2;k<=6;++k) {
        if(t[k]<0 || a[k]<0 || a[k]>t[k] || t[k]>=128)return 64;
        root_pairs+=(k-1)*a[k];
        initial_inversions+=(k-1)*(k-2)/2*a[k];
        residual[k]=t[k]-a[k]; // Infinite root events are already in the initial permutation.
        finite_pairs+=k*(k-1)/2*residual[k];
        total_pairs+=k*(k-1)/2*t[k];
    }
    if(root_pairs!=12 || total_pairs!=78 || finite_pairs+initial_inversions!=66){
        cerr<<"invalid root/event pair accounting\n";return 64;
    }
    auto orders=cyclic_orders(a);
    Solver solver(stod(argv[11]));
    size_t attempted=0,completed=0;
    bool yes=false;
    vector<int> successful_groups;
    Perm successful_initial{};
    for(const auto& groups:orders) {
        ++attempted;
        Perm p{};int position=0,label=0;
        for(int size:groups){for(int i=0;i<size;++i)p[position+i]=label+size-1-i;position+=size;label+=size;}
        Perm initial=p;
        Counts remaining=residual;
        solver.witness.clear();
        if(solver.dfs(p,remaining)){yes=true;successful_groups=groups;successful_initial=initial;break;}
        if(solver.timed)break;
        ++completed;
    }
    double elapsed=chrono::duration<double>(chrono::steady_clock::now()-solver.started).count();
    cout<<"{\"answer\":\""<<(yes?"YES":solver.timed?"TIME":"NO")<<"\",\"t\":";
    json_array(vector<int>(t.begin()+2,t.end()));cout<<",\"a\":";json_array(vector<int>(a.begin()+2,a.end()));
    cout<<",\"residual\":";json_array(vector<int>(residual.begin()+2,residual.end()));
    cout<<",\"initial_inversions\":"<<initial_inversions<<",\"finite_pair_budget\":"<<finite_pairs;
    cout<<",\"cyclic_orders_total\":"<<orders.size()<<",\"orders_attempted\":"<<attempted<<",\"orders_excluded\":"<<completed;
    cout<<",\"nodes\":"<<solver.nodes<<",\"dead_states\":"<<solver.dead.size()<<",\"seconds\":"<<setprecision(12)<<elapsed;
    if(yes){
        cout<<",\"groups\":";json_array(successful_groups);cout<<",\"initial\":";json_array(successful_initial);
        cout<<",\"moves\":[";
        for(size_t i=0;i<solver.witness.size();++i){if(i)cout<<',';cout<<'['<<solver.witness[i].first<<','<<solver.witness[i].second<<']';}
        cout<<']';
    }
    cout<<"}\n";
    return yes?0:solver.timed?3:1;
}
