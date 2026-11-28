// Exact meet-in-the-middle search on strips modulo 5.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <set>
#include <unordered_map>
#include <vector>

using Bits = std::uint32_t;
using PatternTable = std::array<std::array<std::vector<Bits>,25>,2>;
using Cross = std::array<int,5>;
constexpr int N = 117;
constexpr std::array<int,5> width{24,24,23,23,23}; // residue of x-1
constexpr std::array<int,5> caps{17,17,16,16,16};

bool local_free(Bits x, int n) {
    for (int d=1; 4*d<n; ++d)
        if (x & (x>>d) & (x>>(2*d)) & (x>>(3*d)) & (x>>(4*d))) return false;
    return true;
}

PatternTable enumerate() {
    PatternTable table;
    for (int n:{23,24}) {
        for (Bits x=0; x<(1u<<n); ++x) {
            int k=std::popcount(x);
            if (k>=13 && local_free(x,n)) table[n-23][k].push_back(x);
        }
    }
    return table;
}

std::vector<Cross> progressions() {
    std::vector<Cross> edges;
    for(int d=1; 4*d<N; ++d) {
        if (d%5==0) continue;
        for(int a=0; a+4*d<N; ++a) {
            Cross e;
            for(int i=0;i<5;++i) {
                int x=a+i*d;
                e[x%5]=x/5;
            }
            edges.push_back(e);
        }
    }
    return edges;
}

struct Search {
    const PatternTable& table;
    const std::vector<Cross>& edges;
    std::array<int,5> size;
    int sparse;
    bool pin;
    std::array<std::vector<Bits>,5> rows;
    std::array<int,4> order{};
    std::array<Bits,5> saved{};
    std::uint64_t triples=0, matching_pairs=0;
    int most=0;

    Search(const PatternTable& t,const std::vector<Cross>& e,int s,std::array<int,5> sz,bool ends):
        table(t),edges(e),size(sz),sparse(s),pin(ends) {
        int next=0;
        for (int j=0; j<5; ++j) {
            if (j==sparse) continue;
            order[next++]=j;
            for(Bits row:table[width[j]-23][size[j]]) {
                if(pin && j<2 && (!(row&1) || !(row&(1u<<(width[j]-1))))) continue;
                rows[j].push_back(row);
            }
        }
        std::sort(order.begin(),order.end(),[&](int a,int b){return rows[a].size()<rows[b].size();});
    }

    bool run() {
        const auto [f,g,u,v]=order;
        const auto& choices=rows[v];
        const Bits all=(1u<<width[v])-1;
        // A last-fibre pattern is permissible when its omitted points include every forbidden bit.
        std::unordered_map<Bits,std::vector<unsigned>> lookup;
        for(unsigned i=0;i<choices.size();++i) {
            Bits holes=all^choices[i];
            Bits sub=holes;
            for(;;sub=(sub-1)&holes) {
                lookup[sub].push_back(i);
                if(sub==0) break;
            }
        }
        std::vector<Bits> available(choices.size());
        std::vector<unsigned> touched;
        touched.reserve(choices.size());
        using Strip=std::array<Bits,24>;
        std::array<std::array<Strip,256>,3> group{};
        for(Bits a:rows[f]) for(Bits b:rows[g]) {
            std::array<Strip,24> hit{};
            for(const Cross& e:edges) {
                if((a>>e[f]&1) && (b>>e[g]&1))
                    hit[e[u]][e[sparse]] |= 1u<<e[v];
            }
            for(int block=0;block<3;++block) {
                for(unsigned mask=1;mask<256;++mask) {
                    const int pos=8*block+std::countr_zero(mask);
                    const auto& smaller=group[block][mask&(mask-1)];
                    for(int z=0;z<width[sparse];++z)
                        group[block][mask][z]=smaller[z] | hit[pos][z];
                }
            }
            for(Bits c:rows[u]) {
                ++triples;
                const auto& l=group[0][c&255];
                const auto& m=group[1][(c>>8)&255];
                const auto& h=group[2][c>>16];
                touched.clear();
                for(int z=0;z<width[sparse];++z) {
                    auto it=lookup.find(l[z]|m[z]|h[z]);
                    if(it==lookup.end()) continue;
                    for(auto j:it->second) {
                        if(available[j]==0) touched.push_back(j);
                        available[j]|=1u<<z;
                    }
                }
                for(auto j:touched) {
                    Bits ok=available[j];
                    available[j]=0;
                    ++matching_pairs;
                    if(pin && sparse<2 && (!(ok&1) || !(ok&(1u<<(width[sparse]-1))))) continue;
                    most=std::max(most,std::popcount(ok));
                    if(std::popcount(ok)<size[sparse]) continue;
                    for(Bits subset=ok; subset; subset=(subset-1)&ok) {
                        if(std::popcount(subset)!=size[sparse] || !local_free(subset,width[sparse])) continue;
                        if(pin && sparse<2 && (!(subset&1) || !(subset&(1u<<(width[sparse]-1))))) continue;
                        saved[f]=a;saved[g]=b;saved[u]=c;saved[v]=choices[j];saved[sparse]=subset;
                        return true;
                    }
                }
            }
        }
        return false;
    }
};

int main(int argc,char**argv) {
    int small=argc>1?std::stoi(argv[1]):3;
    bool pin=argc>2 && std::stoi(argv[2])!=0;
    if(small<3 || small>5) return 2;
    int selected=argc>3?std::stoi(argv[3]):-1;
    auto patterns=enumerate();
    for (int n : {23,24}) {
        int cap = n==23 ? 16 : 17;
        if(patterns[n-23][cap].empty()) return 3;
        for(int size=cap+1;size<=n;++size)
            if(!patterns[n-23][size].empty()) return 3;
    }
    auto edges=progressions();
    if(edges.size()!=1368) return 3;
    std::cout<<"Cross progressions "<<edges.size()<<", sparse size "<<small<<", endpoint pins "<<pin<<std::endl;
    // Reflection interchanges residues 0/1 and 2/4 of x-1, and fixes residue 3.
    for(int s:{0,2,3}) {
        if(selected>=0 && selected!=s) continue;
        int dense=0;
        for(int j=0;j<5;++j) if(j!=s) dense+=caps[j];
        int deficits=dense+small-69;
        if(deficits<0) continue;
        std::set<std::array<int,5>> profiles;
        for(int z=0;z<5;++z) for(int q=0;q<5;++q) {
            if(z==s || q==s) continue;
            auto sz=caps; sz[s]=small;
            if(deficits>=1) --sz[z];
            if(deficits>=2) --sz[q];
            if(s==3) {
                auto mirror=std::array<int,5>{sz[1],sz[0],sz[4],sz[3],sz[2]};
                sz=std::min(sz,mirror);
            }
            profiles.insert(sz);
        }
        for(auto sz:profiles) {
            Search job(patterns,edges,s,sz,pin);
            bool found=job.run();
            std::cout<<"s="<<s<<" profile";for(int k:sz)std::cout<<" "<<k;
            std::cout<<" triples="<<job.triples<<" partial matches="<<job.matching_pairs
                     <<" maximum available="<<job.most<<" found="<<found<<std::endl;
            if(found) {
                for(int x=0;x<N;++x) if(job.saved[x%5]>>(x/5)&1)std::cout<<x+1<<" ";
                std::cout<<std::endl;
                return 0;
            }
        }
    }
    return 0;
}
