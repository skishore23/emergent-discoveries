#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>

template <int N>
struct RelaySearch {
    std::array<int, N * N> table{};
    std::array<int, N * N> witness{};
    std::uint64_t visited = 0;
    int maximum = 0;

    bool columns_are_sorted() const {
        for (int col = 1; col < N; ++col) {
            for (int row = 0; row < N; ++row) {
                const int left = table[row * N + col - 1];
                const int right = table[row * N + col];
                if (left > right) return false;
                if (left < right) break;
            }
        }
        return true;
    }

    int image_size() const {
        std::array<std::uint32_t, N * N> image{};
        for (int x = 0; x < N; ++x) {
            for (int z = 0; z < N; ++z) {
                std::uint32_t columns = 0;
                for (int y = 0; y < N; ++y) {
                    columns |= 1u << (N * table[x * N + y] + table[z * N + y]);
                }
                for (auto first = columns; first; first &= first - 1) {
                    image[std::countr_zero(first)] |= columns;
                }
            }
        }
        int size = 0;
        for (auto row : image) size += std::popcount(row);
        return size;
    }

    void visit(int position, int next_color) {
        if (position == N * N) {
            if (!columns_are_sorted()) return;
            ++visited;
            const int count = image_size();
            if (count > maximum) {
                maximum = count;
                witness = table;
            }
            return;
        }
        for (int color = 0; color <= std::min(next_color, N - 1); ++color) {
            table[position] = color;
            if (position >= 2 * N - 1 && (position + 1) % N == 0) {
                const auto end = table.begin() + position + 1;
                if (std::lexicographical_compare(end - N, end, end - 2 * N, end - N))
                    continue;
            }
            visit(position + 1, std::max(next_color, color + 1));
        }
    }

    void run() {
        visit(0, 0);
        std::cout << N << ' ' << maximum << ' ' << visited;
        for (int color : witness) std::cout << ' ' << color;
        std::cout << '\n';
    }
};

int main() {
    RelaySearch<2>{}.run();
    RelaySearch<3>{}.run();
    RelaySearch<4>{}.run();
}
