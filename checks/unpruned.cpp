// Enumerate admissible K-subsets of [1,N], taking N=g(K) unless overridden.
// Usage: unpruned K ind(0|1) threads [N]. With ind=0 no lower bounds from smaller K are used: the only
// branches cut are inadmissible ones and those with fewer than K candidates in total.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;

using Word = uint64_t;
constexpr int W = 36, MAX_K = 20;
using Bits = array<Word, W>;
int K, ind;
int g(int k) { return (k+1)*(k+1)/4; }

struct State {
    int size, sum;
    Bits layer[MAX_K+1], used;
};

// Word i of b shifted left by 64*q+r. Never shift a word by 64.
inline Word shifted(const Bits& b, int i, int q, int r) {
    if (i < q) return 0;
    Word v = b[i-q] << r;
    if (r && i > q) v |= b[i-q-1] >> (64-r);
    return v;
}

bool compatible(const State& s, int a) {
    int q = a/64, r = a%64;
    for (int j = 0; j <= s.size; ++j) {
        Word bad = 0;
        // Only old sums can conflict with new sums. Same layer is allowed.
        for (int i = q; i <= s.sum/64; ++i) {
            Word other = s.used[i];
            if (j < s.size) other &= ~s.layer[j+1][i];
            bad |= shifted(s.layer[j], i, q, r) & other;
        }
        if (bad) return false;
    }
    return true;
}

void add(const State& s, int a, State& t) {
    t.size = s.size+1;
    t.sum = s.sum+a;
    t.used.fill(0);
    for (int j = 0; j <= t.size; ++j) {
        for (int i = 0; i < W; ++i) {
            Word v = j <= s.size ? s.layer[j][i] : 0;
            if (j) v |= shifted(s.layer[j-1], i, a/64, a%64);
            t.layer[j][i] = v;
            t.used[i] |= v;
        }
    }
}

struct Search {
    long long nodes = 0;
    vector<int> chosen;
    vector<vector<int>> out;

    // c contains all smaller compatible elements in decreasing order.
    void visit(const State& s, const vector<int>& c) {
        ++nodes;
        int need = K-s.size, n = int(c.size());
        if (!need) { out.push_back(chosen); return; }
        if (n < need) return;
        // Optional induction on smaller sizes only. The m-th smallest of
        // any completion is at most c[need-m] and must be at least g(m).
        if (ind) for (int m = 1; m <= need; ++m)
            if (c[need-m] < g(m)) return;
        if (need == 1) {
            for (int a : c) {
                chosen.push_back(a);
                out.push_back(chosen);
                chosen.pop_back();
            }
            return;
        }
        State t;
        vector<int> next;
        next.reserve(n);
        for (int i = 0; i+need <= n; ++i) {
            if (ind && c[i] < g(need)) break;
            add(s, c[i], t);
            next.clear();
            for (int x = i+1; x < n; ++x)
                if (compatible(t, c[x])) next.push_back(c[x]);
            chosen.push_back(c[i]);
            visit(t, next);
            chosen.pop_back();
        }
    }
};

int main(int argc, char** argv) {
    if (argc != 4 && argc != 5) return 2;
    K = atoi(argv[1]);
    ind = atoi(argv[2]);
    int threads = atoi(argv[3]);
    if (K < 3 || K > MAX_K || (ind != 0 && ind != 1) || threads < 1) return 2;
    int N = argc == 5 ? atoi(argv[4]) : g(K);
    if (N < 1 || N > (64*W-1)/K) return 2;

    vector<array<int,3>> jobs;
    for (int a = N; a >= K; --a)
        for (int b = a-1; b >= K-1; --b)
            for (int d = b-1; d >= K-2; --d)
                if (a != b+d) jobs.push_back({a,b,d});

    long long nodes = 0;
    vector<vector<int>> all;
    #pragma omp parallel for schedule(dynamic,8) num_threads(threads) reduction(+:nodes)
    for (size_t j = 0; j < jobs.size(); ++j) {
        auto top = jobs[j];
        if (ind && (top[1] < g(K-1) || top[2] < g(K-2))) continue;
        State s{}, t{};
        s.layer[0][0] = s.used[0] = 1;
        Search search;
        for (int a : top) {
            add(s, a, t);
            s = t;
            search.chosen.push_back(a);
        }
        vector<int> c;
        for (int x = top[2]-1; x >= 1; --x)
            if (compatible(s, x)) c.push_back(x);
        search.visit(s, c);
        nodes += search.nodes;
        if (!search.out.empty()) {
            #pragma omp critical
            all.insert(all.end(), search.out.begin(), search.out.end());
        }
    }
    sort(all.rbegin(), all.rend());
    vector<vector<int>> want(1);
    for (int i = 0; i < K; ++i) want[0].push_back(g(K)-i);
    if (K == 3) want.push_back({4,2,1});
    bool ok = N == g(K) && all == want;
    printf("k=%d N=%d ind=%d count=%zu as_claimed=%d nodes=%lld\n",
           K, N, ind, all.size(), int(ok), nodes);
    for (size_t z = 0; z < all.size() && z < 5; ++z) {
        for (int i = K-1; i >= 0; --i) printf("%d%c", all[z][i], i ? ' ' : '\n');
    }
    return ok ? 0 : 1;
}
