#!/usr/bin/env python3
"""Second route to the same claims: checks/unpruned.cpp enumerates admissible k-subsets of [1, g(k)]
without the pruning used by witness.py and by the Lean checker. Needs g++ with OpenMP.
Every set it reports is tested from the definition in Python."""
import itertools, os, pathlib, re, subprocess, sys, tempfile
from witness import brute, expected, g, is_admissible

here = pathlib.Path(__file__).resolve().parent
ok = True
with tempfile.TemporaryDirectory() as tmp:
    exe = pathlib.Path(tmp) / "unpruned"
    subprocess.run(["g++", "-std=c++17", "-O3", "-march=native", "-fopenmp", "-o", exe, here / "unpruned.cpp"], check=True)

    def run(k, N):
        r = subprocess.run([exe, str(k), "0", str(os.cpu_count()), str(N)], capture_output=True, text=True)
        head, *rows = r.stdout.splitlines()
        m = re.match(rf"k={k} N={N} ind=0 count=(\d+) ", head)
        return int(m[1]), sorted(tuple(map(int, x.split())) for x in rows), head

    # the program itself against brute force, where there are many sets
    small = [(k, N) for k in range(3, 8) for N in range(g(k) - 1, g(k) + 4)]
    good = all(run(k, N)[0] == len(brute(k, N)) for k, N in small)
    print(f"counts equal brute force in {len(small)} small cases: {good}")
    ok = ok and good
    for k in range(3, 19):
        n, sets, head = run(k, g(k))
        good = n == len(sets) and sets == expected(k) and all(map(is_admissible, sets))
        print(head, "ok" if good else "FAIL", flush=True)
        ok = ok and good
print("CROSSCHECK", "PASSED" if ok else "FAILED")
sys.exit(0 if ok else 1)
