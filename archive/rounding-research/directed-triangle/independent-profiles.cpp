#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <set>
#include <utility>
#include <vector>

using Profile = std::array<int, 7>;

class Enumerate {
public:
    explicit Enumerate(int size) : size(size) {
        for (int a = 1; a < size; ++a)
            for (int b = a+1; b < size; ++b)
                pairs.emplace_back(a,b);
    }

    std::set<Profile> run() {
        // Every graph can be relabelled so a selected maximum-outdegree
        // vertex is first, then its outgoing and incoming neighbors.
        for (int sends=1; sends<size; ++sends) {
            for (int receives=0; sends+receives<size; ++receives) {
                adjacency = {};
                degrees = {};
                for (int i=1; i<=sends; ++i) arc(0,i,true);
                for (int i=sends+1; i<=sends+receives; ++i) arc(i,0,true);
                visit(0,sends);
            }
        }
        return profiles;
    }

private:
    int size;
    std::array<std::array<bool,7>,7> adjacency{};
    Profile degrees{};
    std::vector<std::pair<int,int>> pairs;
    std::set<Profile> profiles;

    void arc(int a, int b, bool enabled) {
        adjacency[a][b] = enabled;
        degrees[a] += enabled ? 1 : -1;
    }

    bool allowed(int a, int b) const {
        for (int i=0; i<size; ++i)
            if (adjacency[b][i] && adjacency[i][a]) return false;
        return true;
    }

    void visit(std::size_t next, int maximum) {
        if (next == pairs.size()) {
            for (int i=0; i<size; ++i)
                if (degrees[i]==0) return;
            auto sorted = degrees;
            std::sort(sorted.begin(),sorted.begin()+size);
            profiles.insert(sorted);
            return;
        }
        auto [a,b] = pairs[next];
        visit(next+1, maximum);
        for (auto [u,v] : {std::pair{a,b},std::pair{b,a}}) {
            if (degrees[u]>=maximum || !allowed(u,v)) continue;
            arc(u,v,true);
            visit(next+1,maximum);
            arc(u,v,false);
        }
    }
};

int main() {
    for (int d=4; d<=7; ++d) {
        auto profiles = Enumerate(d).run();
        for (const auto &profile : profiles) {
            std::cout << d;
            for (int i=0; i<d; ++i) std::cout << '\t' << profile[i];
            std::cout << '\n';
        }
    }
}
