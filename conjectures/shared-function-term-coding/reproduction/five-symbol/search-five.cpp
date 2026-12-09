#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <random>
#include <vector>

constexpr int order = 5;
using Table = std::array<int, order * order>;

int image_size(const Table& table) {
    std::array<std::uint32_t, order * order> image{};
    for (int first_row = 0; first_row < order; ++first_row) {
        for (int second_row = 0; second_row < order; ++second_row) {
            std::uint32_t signatures = 0;
            for (int column = 0; column < order; ++column) {
                const int first = table[order * first_row + column];
                const int second = table[order * second_row + column];
                signatures |= 1u << (order * first + second);
            }
            for (auto bits = signatures; bits; bits &= bits - 1) {
                image[std::countr_zero(bits)] |= signatures;
            }
        }
    }
    int score = 0;
    for (auto outputs : image) score += std::popcount(outputs);
    return score;
}

Table reciprocal(bool replace_zero_row) {
    constexpr std::array<int, order> inverse{0, 1, 3, 2, 4};
    Table table{};
    for (int x = 0; x < order; ++x) {
        for (int y = 0; y < order; ++y) {
            const int original = (x * y + inverse[x]) % order;
            table[order * x + y] = replace_zero_row && x == 0 ? y : original;
        }
    }
    return table;
}

void print_result(const char* name, const Table& table, int score, int checked = 0) {
    std::cout << name << ' ' << score;
    for (int i = 0; i < order * order; ++i) {
        if (i % order == 0) std::cout << ' ';
        std::cout << table[i];
    }
    if (checked != 0) std::cout << ' ' << checked;
    std::cout << '\n';
}

Table search_witness() {
    std::mt19937_64 random(0x52656c61794435ULL);
    const Table original = reciprocal(false);
    const Table modified = reciprocal(true);
    print_result("reciprocal", original, image_size(original));
    print_result("modified", modified, image_size(modified));
    Table quadratic{};
    for (int x = 0; x < order; ++x) {
        for (int y = 0; y < order; ++y) {
            quadratic[x * order + y] = ((x - y) * (x - y) + x + y) % order;
        }
    }
    print_result("published-quadratic", quadratic, image_size(quadratic));
    Table best = modified;
    int best_score = image_size(best);
    for (int restart = 0; restart < 512; ++restart) {
        Table table{};
        for (int& cell : table) cell = random() % order;
        if (restart == 0) table = original;
        if (restart == 1) table = modified;
        int score = image_size(table);
        for (int step = 0; step < 2048; ++step) {
            const int position = random() % table.size();
            const int previous_color = table[position];
            table[position] = (previous_color + 1 + random() % (order - 1)) % order;
            const int candidate = image_size(table);
            const int loss = score - candidate;
            // Start each pass with occasional downhill steps. Finish greedily.
            const int cooling_budget = 1 + (2047 - step) / 256;
            const bool accept_loss = loss > 0 && loss <= cooling_budget && random() % 5 == 0;
            if (loss <= 0 || accept_loss) {
                score = candidate;
                if (score > best_score) {
                    best = table;
                    best_score = score;
                }
            } else {
                table[position] = previous_color;
            }
        }
    }
    print_result("witness", best, best_score);
    return best;
}

void search_neighborhood(Table best) {
    while (true) {
        const int original_score = image_size(best);
        int improved_score = original_score;
        Table improved = best;
        const auto consider = [&](const Table& candidate) {
            const int score = image_size(candidate);
            if (score > improved_score) {
                improved = candidate;
                improved_score = score;
            }
        };
        for (bool column : {false, true}) {
            for (int line = 0; line < order; ++line) {
                for (int colors = 0; colors < 3125; ++colors) {
                    Table candidate = best;
                    int code = colors;
                    for (int position = order - 1; position >= 0; --position) {
                        const int index = column ? position * order + line : line * order + position;
                        candidate[index] = code % order;
                        code /= order;
                    }
                    consider(candidate);
                }
            }
        }
        for (int first = 0; first < order * order; ++first) {
            for (int second = first + 1; second < order * order; ++second) {
                for (int a = 0; a < order; ++a) {
                    if (a == best[first]) continue;
                    for (int b = 0; b < order; ++b) {
                        if (b == best[second]) continue;
                        Table candidate = best;
                        candidate[first] = a;
                        candidate[second] = b;
                        consider(candidate);
                    }
                }
            }
        }
        if (improved_score == original_score) {
            print_result("neighborhood", best, original_score);
            return;
        }
        best = improved;
    }
}

void search_permutation_rows(bool affine_only) {
    using Row = std::array<int, order>;
    constexpr Row identity{0, 1, 2, 3, 4};
    std::vector<Row> candidates;
    Row row = identity;
    while (std::next_permutation(row.begin(), row.end())) {
        const int slope = (row[1] - row[0] + order) % order;
        bool affine = true;
        for (int y = 2; y < order; ++y) {
            affine &= row[y] == (slope * y + row[0]) % order;
        }
        if (!affine_only || affine) candidates.push_back(row);
    }

    Table table{};
    std::copy(identity.begin(), identity.end(), table.begin());
    Table best{};
    int maximum = 0;
    int checked = 0;
    const auto visit = [&](auto&& self, int position, int start) -> void {
        if (position == order) {
            ++checked;
            const int score = image_size(table);
            if (score > maximum) {
                maximum = score;
                best = table;
            }
            return;
        }
        const int end = static_cast<int>(candidates.size()) - (order - position) + 1;
        for (int i = start; i < end; ++i) {
            std::copy(candidates[i].begin(), candidates[i].end(), table.begin() + order * position);
            self(self, position + 1, i + 1);
        }
    };
    visit(visit, 1, 0);
    print_result(affine_only ? "invertible-affine" : "permutation-rows", best, maximum, checked);
}

int main() {
    search_neighborhood(search_witness());
    search_permutation_rows(true);
    search_permutation_rows(false);
}
