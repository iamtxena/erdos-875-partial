#!/usr/bin/env python3
"""Exact check of the finite claims, in pure Python (integers only, standard library only).

  python3 checks/witness.py              all k <= 18 (well under a minute on 12 cores)
  python3 checks/witness.py --kmax 15    smaller range
  python3 checks/witness.py --self-test  comparison with brute force, and planted errors

A set of positive integers is admissible if subsets with equal sums have equal sizes.
g(k) = floor((k+1)^2/4). Claim, for 1 <= k <= 18: the least maximum of an admissible k-set is g(k),
and for k >= 4 the only admissible k-subset of [1, g(k)] is I_k = [g(k)-k+1, g(k)].

SEARCH. Elements are chosen in decreasing order. For the chosen set P, the integer T has the bit
ZERO + L*(|C|-|B|) + (sum C - sum B) for B, C subsets of P. Since L exceeds every sum that occurs, the
set  bad[r] = { sum C - sum B : |C|-|B| != r }  can be read off. If P plus the elements still to come
is admissible, no sum of r elements still to come lies in bad[r]. Three consequences are used:
  (1) candidates in bad[1] are discarded;
  (2) j remaining elements form an admissible j-set, so the largest of them is at least g(j).
      This uses the claim for j < k only, and the program checks k = 1, 2, 3, ... in this order;
  (3) the 2 (or 3) smallest remaining elements have a sum in a known range. If that range lies
      inside bad[2] (or bad[3]), the branch is dead.
Every set found is tested again from the definition by independent code.
"""
import argparse, itertools, multiprocessing as mp, os, sys, time

L = 4096
ZERO = 9 * L + 2048
WIDTH = 19 * L
MASK = (1 << WIDTH) - 1
SPAN = 512
WIN = (1 << SPAN) - 1
OFF = 128            # bad[r] is stored with offset OFF


def g(k):
    return (k + 1) ** 2 // 4


def is_admissible(A):
    """From the definition, layer by layer, with Python sets."""
    layers = [{0}]
    for a in A:
        layers = [{*(layers[j] if j < len(layers) else ()), *(s + a for s in (layers[j - 1] if j else ()))}
                  for j in range(len(layers) + 1)]
    return len(set().union(*layers)) == sum(map(len, layers))


def add(T, x):
    return (T | T << (L + x) | T >> (L + x)) & MASK


def bad_sets(T):
    up, dn = T >> L, T << L
    for m in (1, 2, 4, 8):
        up |= up >> (m * L)
        dn |= dn << (m * L)
    F = up | dn
    return [F >> (ZERO + L * r - OFF) & WIN for r in range(5)]


def covered(bits, lo, hi):
    m = (1 << (hi + 1 - lo)) - 1
    return bits >> lo & m == m


def search(T, cand, q, chosen, out, floor, sumtest=True):
    """Append to out all admissible extensions of `chosen` by q elements of the bitset cand."""
    if q == 0:
        out.append(tuple(reversed(chosen)))
        return
    b0, b1, b2, b3, b4 = bad_sets(T)
    r = q - 1
    while cand.bit_length() - 1 >= floor and cand.bit_count() >= q:
        x = cand.bit_length() - 1
        cand ^= 1 << x
        # y stays a candidate unless y - x is in bad[0] or y + x is in bad[2]
        c = cand & ~(b0 << x >> OFF | b2 >> (OFF + x))
        if r:
            if c.bit_count() < r or c.bit_length() - 1 < g(r):
                continue
            if r >= 3 and sumtest:
                d = c
                for _ in range(r - 3):
                    d ^= 1 << (d.bit_length() - 1)
                y3 = d.bit_length() - 1; d ^= 1 << y3
                y2 = d.bit_length() - 1; d ^= 1 << y2
                y1 = d.bit_length() - 1
                m = (c & -c).bit_length() - 1
                if covered(b2 >> OFF | b1 << x >> OFF | b3 >> (OFF + x), 2 * m + 1, y1 + y2):
                    continue
                if covered(b3 >> OFF | b2 << x >> OFF | b4 >> (OFF + x), 3 * m + 3, y1 + y2 + y3):
                    continue
        search(add(T, x), c, r, chosen + [x], out, g(r - 1) if r > 1 else 1, sumtest)


def job(args):
    k, tops, sumtest = args
    T, chosen = 1 << ZERO, list(tops)
    for x in tops:
        if bad_sets(T)[1] >> (OFF + x) & 1:
            return []
        T = add(T, x)
    cand = ((1 << tops[-1]) - 2) & ~(bad_sets(T)[1] >> OFF)
    out = []
    search(T, cand, k - len(tops), chosen, out, g(k - len(tops)), sumtest)
    return out


def all_sets(k, N, pool=None, sumtest=True):
    """All admissible k-subsets of [1, N], k >= 3, given the claim for smaller k."""
    m = 3 if k >= 14 else 2
    jobs = [(k, t, sumtest) for t in itertools.combinations(range(N, 0, -1), m)
            if all(t[i] >= g(k - i) for i in range(1, m)) and t[0] > g(k - 1)]
    res = pool.imap_unordered(job, jobs) if pool else map(job, jobs)
    found = sorted(A for part in res for A in part)
    assert all(is_admissible(A) for A in found), "search returned an inadmissible set"
    return found


def expected(k):
    I = tuple(range(g(k) - k + 1, g(k) + 1))
    return [(1, 2, 4), (2, 3, 4)] if k == 3 else [I]


def case_ok(k, found):
    """found = all admissible k-subsets of [1, g(k)]. The claim holds iff this is the expected list
    (then all have maximum g(k), so [1, g(k)-1] has none)."""
    return found == expected(k) and all(is_admissible(A) and max(A) == g(k) for A in found)


def largest_sizes_ok(kmax, table):
    """For N <= g(kmax) the largest admissible subset of [1, N] has max{k : g(k) <= N} elements.
    At N = g(kmax), a set of kmax+1 elements would contain a kmax-subset of [1, N-1]."""
    return all(n == max(k for k in range(1, kmax + 1) if g(k) <= N) for N, n in table.items())


def extended(A, extra):
    A = list(A)
    for _ in range(extra):
        A.append(sum(A) + 1)
    return A


def verify(kmax):
    ok = True
    with mp.get_context("fork").Pool(os.cpu_count()) as pool:
        for k in range(1, kmax + 1):
            t = time.time()
            found = all_sets(k, g(k), pool) if k >= 3 else \
                [c for c in itertools.combinations(range(1, g(k) + 1), k) if is_admissible(c)]
            good = case_ok(k, found)
            ok = ok and good
            print(f"k={k:2d}  least maximum {g(k):2d}  sets there: {len(found)}  "
                  f"{found[0][0]}..{found[0][-1]}  {'ok' if good else 'FAIL'}  {time.time()-t:.1f}s", flush=True)
            if not good:
                break
    prefix = extended(expected(kmax)[0], 3)
    good = is_admissible(prefix)
    print(f"prefix {prefix[0]}..{prefix[kmax-1]} continues with {prefix[kmax:]}: {'ok' if good else 'FAIL'}")
    return ok and good


def brute(k, N):
    return [c for c in itertools.combinations(range(1, N + 1), k) if is_admissible(c)]


def self_test():
    fails = []

    def need(name, cond):
        print(("ok    " if cond else "FAIL  ") + name)
        if not cond:
            fails.append(name)

    def direct(A):
        seen = {}
        return all(seen.setdefault(sum(c), r) == r for r in range(len(A) + 1) for c in itertools.combinations(A, r))

    need("definition check agrees with listing all subsets, every subset of [1,11]",
         all(is_admissible(c) == direct(c) for r in range(12) for c in itertools.combinations(range(1, 12), r)))
    n = 0
    good = True
    for k, top in ((3, 14), (4, 15), (5, 16), (6, 17), (7, 18), (8, 20)):
        for N in range(g(k) - 1, top + 1):
            want = brute(k, N)
            n += len(want)
            good = good and all_sets(k, N) == want
    need(f"search equals brute force beyond the thresholds ({n} sets)", good)
    need("search without test (3) gives the same sets, k=9..11, N up to g(k)+3",
         all(all_sets(k, g(k) + e) == all_sets(k, g(k) + e, sumtest=False) for k in (9, 10, 11) for e in range(4)))
    # planted errors: each must be rejected
    need("rejects {2,3,4,5} (2+3=5)", not is_admissible((2, 3, 4, 5)))
    need("accepts {4,5,6,7} (4+7=5+6 is harmless)", is_admissible((4, 5, 6, 7)))
    need("rejects 72..90 and 72..89", not is_admissible(range(72, 91)) and not is_admissible(range(72, 90)))
    need("rejects a missing set", not case_ok(6, []))
    need("rejects an extra set", not case_ok(6, expected(6) + [(6, 8, 9, 10, 11, 12)]))
    need("rejects the claim that k=3 has one set", not case_ok(3, [(2, 3, 4)]))
    need("refutes 'no admissible 9-set in [1,25]'", all_sets(9, 25) != [])
    need("refutes 'the 9-set in [1,26] is unique'", len(all_sets(9, 26)) > 1)
    table = {N: max(k for k in range(1, 9) if brute(k, N)) for N in range(1, 17)}
    need("size formula agrees with brute force, N<=16", largest_sizes_ok(7, table))
    need("rejects a wrong size", not largest_sizes_ok(7, {**table, 15: 7}))
    # broken variants of the search must be caught by the brute-force comparison
    global bad_sets, covered
    keep = bad_sets, covered
    probe = [(5, 13), (6, 16), (7, 18)]
    want = [brute(*p) for p in probe]
    try:
        covered = lambda bits, lo, hi: hi - 2 < lo or keep[1](bits, lo, hi - 2)
        need("detects a sum range that is too short", [all_sets(*p) for p in probe] != want)
        covered = keep[1]
        bad_sets = lambda T: [b | (r == 2) << (OFF + 17) for r, b in enumerate(keep[0](T))]
        need("detects a wrongly forbidden sum", [all_sets(*p) for p in probe] != want)
    finally:
        bad_sets, covered = keep
    return not fails


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--self-test", action="store_true")
    ap.add_argument("--kmax", type=int, default=18, choices=range(3, 19), metavar="K")
    a = ap.parse_args()
    ok = self_test() if a.self_test else verify(a.kmax)
    print(("SELF-TEST " if a.self_test else "WITNESS CHECK ") + ("PASSED" if ok else "FAILED"))
    sys.exit(0 if ok else 1)
