#!/usr/bin/env python3
"""Draw both figures from sets recomputed by checks/witness.py. Needs matplotlib. About half a minute."""
import multiprocessing as mp, os, pathlib, sys
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

here = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(here.parent / "checks"))
sys.dont_write_bytecode = True
from witness import all_sets, brute, case_ok, g

INK, SOFT, GRID, BLUE, ORANGE = "#191919", "#666666", "#e6e6e6", "#257de0", "#f47230"
plt.rcParams.update({"font.family": "DejaVu Sans", "font.size": 10, "text.color": INK, "axes.labelcolor": SOFT,
                     "xtick.color": SOFT, "ytick.color": SOFT, "axes.edgecolor": GRID, "svg.hashsalt": "875"})

with mp.get_context("fork").Pool(os.cpu_count()) as pool:
    found = {k: brute(k, g(k)) if k < 3 else all_sets(k, g(k), pool) for k in range(1, 19)}
assert all(case_ok(k, found[k]) for k in found)
least = {k: min(map(max, found[k])) for k in found}
assert least[17] == 81 and least[18] == 90 and found[18] == [tuple(range(73, 91))]
size = {N: max(k for k in least if least[k] <= N) for N in range(1, 91)}


def save(fig, name):
    for ext, meta in (("png", {}), ("svg", {"Date": None})):
        fig.savefig(here / f"{name}.{ext}", dpi=170, bbox_inches="tight", facecolor="white", metadata=meta)
    plt.close(fig)


def bare(ax):
    for s in ("top", "right", "left"):
        ax.spines[s].set_visible(False)
    ax.tick_params(length=0)


# 1. the sets themselves
fig, ax = plt.subplots(figsize=(9, 5.4))
for k, sets in found.items():
    c = ORANGE if k == 18 else BLUE
    A = sets[-1]
    ax.plot(A, [k] * k, "s", ms=4.6, color=c, mec="white", mew=0.5)
    note = f"{least[k]}" + ("   (also {1, 2, 4})" if k == 3 else "")
    ax.text(least[k] + 1.2, k, note, va="center", fontsize=9, color=INK)
bare(ax)
ax.set(xlim=(0, 95), ylim=(18.9, 0.2), yticks=range(1, 19), xlabel="positive integers", ylabel="size k")
ax.set_xticks(range(0, 91, 10))
ax.grid(axis="x", color=GRID, lw=0.8); ax.set_axisbelow(True)
ax.set_title("Admissible k-sets with the least possible maximum", loc="left", fontsize=12, color=INK)
save(fig, "extremal_sets")

# 2. largest size
fig, ax = plt.subplots(figsize=(9, 4.4))
for lo, hi, c, lab in ((1, 80, BLUE, "N ≤ 80: already known (Balsa 2026)"), (81, 90, ORANGE, "81 ≤ N ≤ 90: this submission")):
    ax.plot(range(lo, hi + 1), [size[N] for N in range(lo, hi + 1)], "o", ms=4.6, color=c, mec="white", mew=0.5, label=lab)
bare(ax)
ax.set(xlim=(0, 95), ylim=(0, 19.5), xlabel="N", ylabel="largest admissible subset of [1, N]", yticks=range(0, 19, 3))
ax.set_xticks(range(0, 91, 10))
ax.grid(axis="y", color=GRID, lw=0.8); ax.set_axisbelow(True)
ax.annotate("17 for 81 ≤ N ≤ 89", (85, 17), (70, 14.2), fontsize=9, color=INK, arrowprops={"arrowstyle": "-", "color": SOFT, "lw": 0.8})
ax.text(91.2, 18, "18", va="center", fontsize=9)
ax.legend(frameon=False, loc="upper left", fontsize=9)
ax.set_title("Size of the largest admissible subset of [1, N]", loc="left", fontsize=12, color=INK)
save(fig, "largest_size")
print("figures written; least maxima", list(least.values()))
