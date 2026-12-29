#include <cstdio>
#include <cstdint>
#include <vector>
#include <algorithm>

int main() {
    const uint32_t N = 99999999;
    std::vector<uint64_t> v(N);
    uint64_t p10[16];
    p10[0] = 1;
    for (int i = 1; i < 16; i++) p10[i] = p10[i - 1] * 10;

    for (uint32_t x = 1; x <= N; x++) {
        int d[8], L = 0;
        uint32_t t = x;
        while (t) { d[L++] = t % 10; t /= 10; }
        uint64_t s = 0;
        for (int k = 0; k <= 2 * L - 2; k++) {
            int lo = k - (L - 1); if (lo < 0) lo = 0;
            int hi = k < L - 1 ? k : L - 1;
            int m = 0;
            for (int i = lo; i <= hi; i++) {
                int a = d[i], b = d[k - i];
                int mn = a < b ? a : b;
                if (mn > m) m = mn;
            }
            s += (uint64_t)m * p10[k];
        }
        v[x - 1] = s;
    }

    std::sort(v.begin(), v.end());

    uint64_t best[21] = {0};
    size_t i = 0;
    while (i < v.size()) {
        size_t j = i;
        while (j < v.size() && v[j] == v[i]) j++;
        size_t c = j - i;
        if (c >= 1 && c <= 20 && best[c] == 0) best[c] = v[i];
        i = j;
    }

    for (int n = 1; n <= 20; n++)
        printf("%d %llu\n", n, (unsigned long long)best[n]);
    return 0;
}