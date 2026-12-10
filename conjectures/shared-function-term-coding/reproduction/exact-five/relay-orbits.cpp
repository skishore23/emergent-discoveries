#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>

using Clock = std::chrono::steady_clock;

struct OrbitMask {
    std::array<std::uint64_t, 3> words{};

    void insert(int i) {
        words[i / 64] |= UINT64_C(1) << (i % 64);
    }

    void unite(const OrbitMask& other) {
        for (std::size_t i = 0; i < words.size(); ++i) words[i] |= other.words[i];
    }

    int weight(const OrbitMask& two) const {
        int total = 0;
        for (std::size_t i = 0; i < words.size(); ++i) {
            total += 4 * std::popcount(words[i]) - 2 * std::popcount(words[i] & two.words[i]);
        }
        return total;
    }
};

constexpr int power(int a, int b) {
    int result = 1;
    for (int i = 0; i < b; ++i) result *= a;
    return result;
}

template<int N>
class Search {
    using Digits = std::array<int, N>;
    using Table = std::array<int, N>;
    static constexpr int row_count = power(N, N);
    static constexpr int word_count = power(N, 4);
    static constexpr int pairs = N * (N - 1) / 2;
    static constexpr int marked_capacity = 2 * N * N - N;
    static constexpr int ties_all = (1 << (N - 1)) - 1;

    struct Row {
        Digits digit;
        std::array<int, N + 1> used_after;
        int ties;
        int backwards;
        unsigned palette;
    };
    struct Prefix {
        int first;
        int second;
        int used;
        int ties;
    };

    std::vector<Row> rows;
    std::array<int, word_count> orbit_id;
    OrbitMask size_two;
    std::vector<OrbitMask> rectangle_orbits;
    std::vector<int> pair_ranks;
    std::vector<Prefix> seeds;
    Table table{};
    Table witness{};
    std::uint64_t nodes = 0;
    std::size_t completed = 0;
    std::uint64_t full_tables = 0;
    int target = 0;
    bool relaxed = false;
    bool timed_out = false;
    int first_pair_rank = 0;
    int witness_image = 0;
    Clock::time_point deadline;

    static int word(int a, int b, int c, int d) {
        return ((a * N + b) * N + c) * N + d;
    }

    static std::size_t pair_index(int first, int second) {
        if (first > second) std::swap(first, second);
        return static_cast<std::size_t>(second) * (second + 1) / 2 + first;
    }

    void init_orbits() {
        orbit_id.fill(-1);
        int id = 0;
        for (int a = 0; a < N; ++a) {
            for (int b = 0; b < N; ++b) {
                for (int c = 0; c < N; ++c) {
                    for (int d = 0; d < N; ++d) {
                        const int direct = word(a, b, c, d);
                        if ((a == c && b == d) || (a == b && c == d) || orbit_id[direct] >= 0) continue;
                        orbit_id[direct] = id;
                        orbit_id[word(b, a, d, c)] = id;
                        orbit_id[word(c, d, a, b)] = id;
                        orbit_id[word(d, c, b, a)] = id;
                        if (a == d && b == c) size_two.insert(id);
                        ++id;
                    }
                }
            }
        }
        if (id > 192) std::abort();
    }

    void init_rows() {
        rows.resize(row_count);
        for (int code = 0; code < row_count; ++code) {
            Row& row = rows[code];
            int rest = code;
            for (int i = N - 1; i >= 0; --i) {
                row.digit[i] = rest % N;
                row.palette |= 1u << row.digit[i];
                rest /= N;
            }
            for (int i = 0; i < N - 1; ++i) {
                if (row.digit[i] == row.digit[i + 1]) row.ties |= 1 << i;
                if (row.digit[i] > row.digit[i + 1]) row.backwards |= 1 << i;
            }
            for (int initial_used = 0; initial_used <= N; ++initial_used) {
                int used = initial_used;
                for (int symbol : row.digit) {
                    if (symbol > used) {
                        used = -1;
                        break;
                    }
                    if (symbol == used) ++used;
                }
                row.used_after[initial_used] = used;
            }
        }
    }

    void init_pairs() {
        rectangle_orbits.resize(pair_index(row_count - 1, row_count - 1) + 1);
        for (int b = 0; b < row_count; ++b) {
            for (int a = 0; a <= b; ++a) {
                OrbitMask& mask = rectangle_orbits[pair_index(a, b)];
                for (int y = 0; y < N; ++y) {
                    for (int w = y + 1; w < N; ++w) {
                        const int key = word(rows[a].digit[y], rows[a].digit[w],
                                             rows[b].digit[y], rows[b].digit[w]);
                        const int id = orbit_id[key];
                        if (id >= 0) mask.insert(id);
                    }
                }
            }
        }
    }

    bool canonical_pair(int first, int second, const std::vector<Digits>& permutations) const {
        for (const auto& perm : permutations) {
            for (bool reversed : {false, true}) {
                const Digits& top = rows[reversed ? second : first].digit;
                const Digits& bottom = rows[reversed ? first : second].digit;
                Digits columns{};
                for (int i = 0; i < N; ++i) columns[i] = N * perm[top[i]] + perm[bottom[i]];
                std::sort(columns.begin(), columns.end());
                int x = 0;
                int z = 0;
                for (int col : columns) {
                    x = x * N + col / N;
                    z = z * N + col % N;
                }
                if (x < first || (x == first && z < second)) return false;
            }
        }
        return true;
    }

    void init_seeds() {
        std::vector<Digits> permutations;
        Digits perm{};
        for (int i = 0; i < N; ++i) perm[i] = i;
        do {
            permutations.push_back(perm);
        } while (std::next_permutation(perm.begin(), perm.end()));
        for (int first = 0; first < row_count; ++first) {
            const Row& top = rows[first];
            const int used_top = top.used_after[0];
            if (top.backwards || used_top < 0) continue;
            for (int second = first; second < row_count; ++second) {
                const Row& bottom = rows[second];
                const int used = bottom.used_after[used_top];
                if ((top.ties & bottom.backwards) || used < 0) continue;
                if (canonical_pair(first, second, permutations)) {
                    seeds.push_back({first, second, used, top.ties & bottom.ties});
                }
            }
        }
    }

    static int signature_key(Digits columns) {
        std::sort(columns.begin(), columns.end());
        int result = 0;
        for (int value : columns) result = result * N * N + value;
        return result;
    }

    void init_pair_ranks() {
        std::vector<int> color_orbits(power(N * N, N), -1);
        for (const Prefix& seed : seeds) {
            const int rank = seed.first * row_count + seed.second;
            Digits colors{};
            for (int i = 0; i < N; ++i) colors[i] = i;
            do {
                for (bool reverse : {false, true}) {
                    const Row& a = rows[reverse ? seed.second : seed.first];
                    const Row& b = rows[reverse ? seed.first : seed.second];
                    Digits columns{};
                    for (int y = 0; y < N; ++y) columns[y] = N * colors[a.digit[y]] + colors[b.digit[y]];
                    int& entry = color_orbits[signature_key(columns)];
                    if (entry != -1 && entry != rank) std::abort();
                    entry = rank;
                }
            } while (std::next_permutation(colors.begin(), colors.end()));
        }
        pair_ranks.resize(rectangle_orbits.size());
        for (int b = 0; b < row_count; ++b) {
            for (int a = 0; a <= b; ++a) {
                Digits columns{};
                for (int y = 0; y < N; ++y) columns[y] = N * rows[a].digit[y] + rows[b].digit[y];
                const int rank = color_orbits[signature_key(columns)];
                if (rank < 0) std::abort();
                pair_ranks[pair_index(a, b)] = rank;
            }
        }
    }

    unsigned pair_palette(unsigned palette) const {
        unsigned result = 0;
        for (int a = 0; a < N; ++a) {
            if (palette & (1u << a)) result |= palette << (N * a);
        }
        return result;
    }

    int exact_marks() const {
        unsigned used = 0;
        unsigned row_pairs = 0;
        unsigned col_pairs = 0;
        for (int i = 0; i < N; ++i) {
            const unsigned palette = rows[table[i]].palette;
            used |= palette;
            row_pairs |= pair_palette(palette);
            unsigned column = 0;
            for (int code : table) column |= 1u << rows[code].digit[i];
            col_pairs |= pair_palette(column);
        }
        return std::popcount(row_pairs) + std::popcount(col_pairs) - std::popcount(used);
    }

    int literal_score(const Table& input) const {
        std::array<bool, word_count> image{};
        for (int a : input) {
            for (int b : input) {
                for (int y = 0; y < N; ++y) {
                    for (int w = 0; w < N; ++w) {
                        image[word(rows[a].digit[y], rows[a].digit[w],
                                   rows[b].digit[y], rows[b].digit[w])] = true;
                    }
                }
            }
        }
        return std::count(image.begin(), image.end(), true);
    }

    bool upper_passes(const OrbitMask& mask, int known_row_pairs) const {
        return marked_capacity + 4 * pairs * (pairs - known_row_pairs) + mask.weight(size_two) >= target;
    }

    void visit(int filled, int used, int ties, OrbitMask mask) {
        if (filled == N) {
            ++full_tables;
            if (relaxed || mask.weight(size_two) + exact_marks() >= target) {
                witness = table;
                witness_image = literal_score(witness);
            }
            return;
        }
        const int already_known = filled * (filled - 1) / 2;
        for (int code = table[filled - 1]; code < row_count; ++code) {
            if (((++nodes) & UINT64_C(0xffff)) == 0 && Clock::now() >= deadline) {
                timed_out = true;
                return;
            }
            const Row& row = rows[code];
            const int new_used = row.used_after[used];
            if ((row.backwards & ties) || new_used < 0) continue;
            OrbitMask next = mask;
            bool feasible = true;
            for (int previous = 0; previous < filled; ++previous) {
                const auto index = pair_index(table[previous], code);
                if (!pair_ranks.empty() && pair_ranks[index] < first_pair_rank) {
                    feasible = false;
                    break;
                }
                next.unite(rectangle_orbits[index]);
                if (!upper_passes(next, already_known + previous + 1)) {
                    feasible = false;
                    break;
                }
            }
            if (!feasible) continue;
            table[filled] = code;
            visit(filled + 1, new_used, ties & row.ties, next);
            if (timed_out || witness_image > 0) return;
        }
    }

public:
    explicit Search(bool use_pair_ranks = false) {
        init_orbits();
        init_rows();
        init_pairs();
        init_seeds();
        if (use_pair_ranks) init_pair_ranks();
    }

    int score(const Table& input) {
        table = input;
        OrbitMask mask;
        for (int x = 0; x < N; ++x) {
            for (int z = x + 1; z < N; ++z) {
                mask.unite(rectangle_orbits[pair_index(input[x], input[z])]);
            }
        }
        const int weighted = exact_marks() + mask.weight(size_two);
        if (weighted != literal_score(input)) std::abort();
        return weighted;
    }

    bool run(int threshold, bool use_relaxation, int seconds) {
        deadline = Clock::now() + std::chrono::seconds(seconds);
        target = threshold;
        relaxed = use_relaxation;
        nodes = 0;
        completed = 0;
        full_tables = 0;
        timed_out = false;
        witness_image = 0;
        for (const Prefix& seed : seeds) {
            first_pair_rank = seed.first * row_count + seed.second;
            table[0] = seed.first;
            table[1] = seed.second;
            const OrbitMask mask = rectangle_orbits[pair_index(seed.first, seed.second)];
            if (upper_passes(mask, 1)) visit(2, seed.used, seed.ties, mask);
            if (timed_out || witness_image > 0) break;
            ++completed;
        }

        std::cout << N << ' ' << threshold << ' ' << (relaxed ? "relaxed " : "exact ")
                  << (timed_out ? "timeout" : witness_image > 0 ? "survived" : "infeasible")
                  << ' ' << completed << '/' << seeds.size() << ' ' << nodes << ' ' << full_tables;
        if (witness_image > 0) {
            std::cout << ' ' << witness_image;
            for (int code : witness) {
                std::cout << ' ';
                for (int symbol : rows[code].digit) std::cout << symbol;
            }
        }
        std::cout << std::endl;
        return !timed_out && witness_image == 0;
    }
};

int main(int argc, char** argv) {
    if (argc == 3 || argc == 4) {
        Search<5> five(argc == 4);
        const int threshold = std::atoi(argv[1]);
        const bool relaxed = std::atoi(argv[2]) == 1;
        if (threshold < 400 || threshold > 445) return 1;
        five.run(threshold, relaxed, 120);
        return 0;
    }
    if (argc != 1) return 1;
    Search<2> binary;
    int maximum = 0;
    for (int top = 0; top < 4; ++top) {
        for (int bottom = 0; bottom < 4; ++bottom) maximum = std::max(maximum, binary.score({top, bottom}));
    }
    if (maximum != 10) return 1;
    Search<4> four;
    if (four.score({5, 43, 108, 183}) != 162) return 1;  // 0011, 0223, 1230, 2313
    if (four.score({6, 43, 109, 115}) != 162) return 1; // 0012, 0223, 1231, 1303
    if (!four.run(163, false, 120)) return 1;

    Search<5> five;
    if (five.score({3012, 2694, 2480, 413, 1383}) != 399) return 1;
    for (int threshold : {445, 443, 441, 439, 437, 433, 429}) {
        if (!five.run(threshold, true, 120)) break;
    }
}
