#include <array>
#include <cstdint>
#include <iostream>

// An independent cover: keep row order fixed, sort whole columns, and
// normalize colors in column-major order. Score by literal input quadruples.
class Replay {
    int order;
    int words;
    std::array<int, 16> table{};
    std::array<int, 16> best_table{};
    std::uint64_t covered = 0;
    int best = 0;

    void score() {
        ++covered;
        std::array<bool, 256> seen{};
        int distinct = 0;
        for (int x1 = 0; x1 < order; ++x1)
            for (int x2 = 0; x2 < order; ++x2)
                for (int y1 = 0; y1 < order; ++y1)
                    for (int y2 = 0; y2 < order; ++y2) {
                        int code = table[order * y1 + x1];
                        code = code * order + table[order * y2 + x1];
                        code = code * order + table[order * y1 + x2];
                        code = code * order + table[order * y2 + x2];
                        if (!seen[code]) {
                            seen[code] = true;
                            ++distinct;
                        }
                    }
        if (distinct > best) {
            best = distinct;
            best_table = table;
        }
    }

    void enumerate(int col, int minimum_word, int distinct_colors) {
        if (col == order) {
            score();
            return;
        }
        for (int word = minimum_word; word < words; ++word) {
            int place = words;
            int used = distinct_colors;
            int row = 0;
            for (; row < order; ++row) {
                place /= order;
                const int color = (word / place) % order;
                if (color > used) break;
                if (color == used) ++used;
                table[order * col + row] = color;
            }
            if (row == order) enumerate(col + 1, word, used);
        }
    }

public:
    explicit Replay(int n) : order(n), words(1) {
        for (int i = 0; i < n; ++i) words *= n;
    }

    void run() {
        enumerate(0, 0, 0);
        std::cout << order << ' ' << best << ' ' << covered;
        for (int row = 0; row < order; ++row)
            for (int col = 0; col < order; ++col)
                std::cout << ' ' << best_table[order * col + row];
        std::cout << '\n';
    }
};

int main() {
    for (int n = 2; n <= 4; ++n) Replay(n).run();
}
