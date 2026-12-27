// Case split for the Lean search. Untrusted: Lean checks that the cases are complete (`eat`) and dead (`start`).
// Prints, for one k, "rows expansions i1 i2 ..." for each case, where index i stands for the element 90-i.
// The two counts estimate the kernel's work. A case with more than LIMIT rows is split by the next element.
// Usage: gen_leaves K LIMIT
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;
typedef unsigned __int128 U; typedef uint64_t u;
const int S = 1024, D = 9, NW = 2*S/64;               // sums -S..S-1, size differences -D..D
struct T { u b[2*D+1][NW]; };
int K; int g(int k) { return (k+1)*(k+1)/4; }
void sh(u* o, const u* a, int x) {                     // o |= a shifted by x
  int q = abs(x) >> 6, r = abs(x) & 63;
  for (int i = 0; i+q < NW; i++) {
    if (x >= 0) { o[i+q] |= a[i] << r; if (r && i+q+1 < NW) o[i+q+1] |= a[i] >> (64-r); }
    else { o[i] |= a[i+q] >> r; if (r && i+q+1 < NW) o[i] |= a[i+q+1] << (64-r); }
  }
}
T add(const T& s, int x) { T t = s; for (int d = 0; d <= 2*D; d++) { if (d) sh(t.b[d], s.b[d-1], x); if (d < 2*D) sh(t.b[d], s.b[d+1], -x); } return t; }
bool get(const u* a, int s) { s += S; return s >= 0 && s < 2*S && (a[s>>6] >> (s&63) & 1); }
int pc(U x) { return __builtin_popcountll((u)x) + __builtin_popcountll((u)(x>>64)); }
int top(U v) { u h = v>>64; return h ? 127-__builtin_clzll(h) : v ? 63-__builtin_clzll((u)v) : -1; }
int low(U v) { return (u)v ? __builtin_ctzll((u)v) : 64+__builtin_ctzll((u)(v>>64)); }
void others(const T& t, int r, u* F) { fill(F, F+NW, 0); for (int d = 0; d <= 2*D; d++) if (d-D != r) for (int i = 0; i < NW; i++) F[i] |= t.b[d][i]; }
struct Cost { long long rows = 0, exp = 0; };
void visit(const T& t, U c, int q, Cost& z) {
  if (!q) return;
  z.exp++;
  u F[5][NW]; for (int r = 0; r < 5; r++) others(t, r, F[r]);
  int q2 = q-1;
  while (pc(c) >= q && top(c) >= g(q)) {
    int x = top(c); c ^= (U)1 << x; z.rows++;
    U n = 0; for (U v = c; v; v &= v-1) { int y = low(v); if (!get(F[0], y-x) && !get(F[2], y+x)) n |= (U)1 << y; }
    if (q2 && (pc(n) < q2 || top(n) < g(q2))) continue;
    if (q2 >= 3) {
      U w = n; for (int i = 0; i < q2-3; i++) w ^= (U)1 << top(w);
      int h[3]; for (int& y : h) { y = top(w); w ^= (U)1 << y; }
      auto dead = [&](int r, int lo, int hi) { for (int s = lo; s <= hi; s++) if (!get(F[r], s) && !get(F[r-1], s-x) && !get(F[r+1], s+x)) return false; return true; };
      int M = low(n);
      if (dead(2, 2*M+1, h[1]+h[2]) || dead(3, 3*M+3, h[0]+h[1]+h[2])) continue;
    }
    visit(add(t, x), n, q2, z);
  }
}
Cost cost(const vector<int>& p) {
  T t{}; t.b[D][S/64] = 1; int x = 0, m = p.size(); u F[NW]; Cost none, z; none.exp = 1;
  for (int i : p) { x = 90-i; others(t, 1, F); if (get(F, x)) return none; t = add(t, x); }
  U c = ((U)1 << x) - 2; others(t, 1, F);
  for (int y = 1; y < x; y++) if (get(F, y)) c &= ~((U)1 << y);
  if (pc(c) < K-m || top(c) < g(K-m)) return none;
  visit(t, c, K-m, z); return z;
}
struct Leaf { vector<int> p; Cost z; };
void emit(vector<int> p, long long limit, vector<Leaf>& out) {
  if (!p.empty()) { Cost z = cost(p); if ((z.rows <= limit && p.size() >= 2) || (int)p.size() >= K-3 || !z.rows) { out.push_back({p, z}); return; } }
  int lo = p.empty() ? 90-g(K) : p.back()+1, hi = 90-g(K-max((int)p.size(), 1));
  vector<vector<Leaf>> c(max(0, hi-lo+1));
  #pragma omp taskloop shared(c) grainsize(1)
  for (int i = lo; i <= hi; i++) { auto q = p; q.push_back(i); emit(q, limit, c[i-lo]); }
  for (auto& v : c) out.insert(out.end(), v.begin(), v.end());
}
int main(int argc, char** argv) {
  if (argc != 3) return 2;
  K = atoi(argv[1]); vector<Leaf> out;
  if (K < 4 || K > 18) return 2;
  #pragma omp parallel
  #pragma omp single
  emit({}, atoll(argv[2]), out);
  for (auto& l : out) { printf("%lld %lld", l.z.rows, l.z.exp); for (int i : l.p) printf(" %d", i); puts(""); }
}
