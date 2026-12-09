#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <vector>

using Row = std::array<int, 5>;
using Outputs = std::array<std::uint64_t, 10>;

int main() {
    Row row{0, 1, 2, 3, 4};
    std::vector<Row> permutations;
    std::vector<bool> affine;
    do {
        permutations.push_back(row);
        const int slope = (row[1] - row[0] + 5) % 5;
        affine.push_back(row[2] == (row[0] + 2 * slope) % 5 &&
                         row[3] == (row[0] + 3 * slope) % 5 &&
                         row[4] == (row[0] + 4 * slope) % 5);
    } while (std::next_permutation(row.begin(), row.end()));
    const int count = static_cast<int>(permutations.size());
    std::vector<Outputs> contributions(count * count);
    for (int p = 0; p < count; ++p) {
        for (int q = p; q < count; ++q) {
            const Row& top = permutations[p];
            const Row& bottom = permutations[q];
            Outputs& words = contributions[count * p + q];
            for (int y = 0; y < 5; ++y) {
                for (int w = 0; w < 5; ++w) {
                    const int u = 5 * top[y] + top[w];
                    const int v = 5 * bottom[y] + bottom[w];
                    const int direct = 25 * u + v;
                    const int swapped = 25 * v + u;
                    words[direct / 64] |= UINT64_C(1) << (direct % 64);
                    words[swapped / 64] |= UINT64_C(1) << (swapped % 64);
                }
            }
        }
    }
    const auto extend = [&](Outputs& words, const std::array<int, 5>& rows, int to) {
        for (int from = 0; from < to; ++from) {
            const Outputs& addition = contributions[count * rows[from] + rows[to]];
            for (std::size_t k = 0; k < words.size(); ++k) words[k] |= addition[k];
        }
    };
    int maximum = 0;
    int affine_maximum = 0;
    int visited = 0;
    int affine_visited = 0;
    std::array<int, 5> rows{};
    for (rows[1] = 1; rows[1] < count - 3; ++rows[1]) {
        // The identity already produces all equal-row outputs.
        Outputs first = contributions[0];
        extend(first, rows, 1);
        for (rows[2] = rows[1] + 1; rows[2] < count - 2; ++rows[2]) {
            Outputs second = first;
            extend(second, rows, 2);
            for (rows[3] = rows[2] + 1; rows[3] < count - 1; ++rows[3]) {
                Outputs third = second;
                extend(third, rows, 3);
                for (rows[4] = rows[3] + 1; rows[4] < count; ++rows[4]) {
                    Outputs complete = third;
                    extend(complete, rows, 4);
                    int size = 0;
                    for (auto word : complete) size += std::popcount(word);
                    ++visited;
                    maximum = std::max(maximum, size);
                    if (std::all_of(rows.begin(), rows.end(), [&](int index) { return affine[index]; })) {
                        ++affine_visited;
                        affine_maximum = std::max(affine_maximum, size);
                    }
                }
            }
        }
    }
    std::cout << "permutation-rows " << maximum << ' ' << visited << '\n';
    std::cout << "invertible-affine " << affine_maximum << ' ' << affine_visited << '\n';
    return !(maximum == 365 && visited == 7940751 && affine_maximum == 365 && affine_visited == 3876);
}
