# The least possible 18th term of an admissible sequence is 90

**Erdős problem:** [#875](https://www.erdosproblems.com/875) (finite prefixes; closely related to [#874](https://www.erdosproblems.com/874))
**Submission type:** partial result, exact finite values
**Public name:** Txena

## Claim

A set of positive integers is *admissible* if finite subsets with equal sums always have equal sizes. An infinite sequence $a_1<a_2<\cdots$ is admissible if its set of terms is. Put
$$g(k)=\Big\lfloor\frac{(k+1)^2}4\Big\rfloor,\qquad I_k=[\,g(k)-k+1,\;g(k)\,]\ \text{(integers)}.$$

> **Theorem.**
> 1. Every infinite admissible sequence has $a_{18}\ge90$. Equality occurs, and it forces the first 18 terms to be $73,74,\dots,90$.
> 2. For $1\le k\le18$, the least possible value of $a_k$, and the least possible maximum of an admissible $k$-set, is $g(k)$.
> 3. For $4\le k\le18$, $I_k$ is the only admissible $k$-subset of $[1,g(k)]$.
> 4. For $1\le N\le90$, the largest admissible subset of $[1,N]$ has $k$ elements, where $g(k)\le N<g(k+1)$. This is 17 for $81\le N\le89$ and 18 for $N=90$.

The whole theorem is proved in Lean 4 without Mathlib. The part we did not find in earlier work is $81\le N\le90$, which includes the 18th term.

## Relation to #875 and earlier work

**This does not answer #875.** The problem asks how slowly an infinite admissible sequence can grow, and how small its gaps can be. The theorem gives the least value of single terms up to the 18th. It says nothing about growth rates or gaps. The minima are not attained together: the sequence with $a_{18}=90$ has $a_{17}=89$, not 81.

**The gap question is reported answered elsewhere**, by [Howe, Huffman, Kohlmeyer and Kruer](https://hexagonmath.org/pdf/2611.00581v1). The problem page lists their paper as a claim.

**Earlier finite results.**

- Straus found the intervals $I_k$. [Erdős, Nicolas and Sárközy (1991)](https://www.numdam.org/item/JTNB_1991__3_1_55_0.pdf) conjectured the size in part 4 for all $N$ and listed the largest sets through $N=50$.
- [Nicolas (1999)](https://www.numdam.org/article/AST_1999__258__205_0.pdf) checked a conjecture on the form of the largest sets for $20<N\le60$ and tabulated the number of admissible sets through $N=80$.
- [Deshouillers and Freiman](https://www.numdam.org/article/AST_1999__258__141_0.pdf) proved the size formula for all sufficiently large $N$.
- [David Balsa (December 2026)](https://erdosproblemaday.com/submission/ap5tov) determined the sizes through $N=80$. With Straus's interval, this already gives 81 as the least 17th term.

We found no earlier treatment of $81\le N\le90$. The search was limited and we claim no priority.

## Proof

**Intervals are admissible (Straus).** Among $k$ consecutive integers ending at $M$, the least sum of $r+1$ elements exceeds the greatest sum of $r$ elements by $M-(k-1)-r(k-1-r)$, for $0\le r<k$. Since $r(k-1-r)\le\lfloor(k-1)^2/4\rfloor=g(k)-k$, this is at least 1 when $M=g(k)$. So sums of more elements are always larger, and $I_k$ is admissible.

**From finite sets to sequences.** The first $k$ terms of an admissible sequence form an admissible set. Conversely, extend a finite admissible set by repeatedly adding one plus the sum of all current elements. A sum using the new element exceeds every sum that does not, and if two equal sums both use it, it can be cancelled. So the extension stays admissible, and every least maximum is attained as a $k$-th term.

**The finite search.** Parts 1 to 4 reduce to one statement for each $k\le18$:

> $(\ast_k)$ The only admissible $k$-subset of $[1,g(k)]$ is $I_k$. For $k=3$ there are two, $\{1,2,4\}$ and $\{2,3,4\}$.

These sets all have maximum $g(k)$, so no admissible $k$-set lies in $[1,g(k)-1]$. Part 4 follows because subsets of admissible sets are admissible: a set of more than $k$ elements in $[1,N]$, $N<g(k+1)$, would contain a $(k+1)$-set there. For $N=90$ and 19 elements, removing the largest would leave an 18-set in $[1,89]$.

The statements $(\ast_k)$ are proved in the order $k=1,2,\dots,18$, with $k\le3$ by hand. For $k\ge4$, choose the elements in decreasing order. For the set $P$ chosen so far and an integer $r$, let
$$\mathrm{Bad}_r(P)=\Big\{\sum C-\sum B:\ B,C\subseteq P,\ |C|-|B|\ne r\Big\}.$$
If $P\cup R$ is admissible with $R$ disjoint from $P$, then no sum of $r$ elements of $R$ lies in $\mathrm{Bad}_r(P)$: otherwise $\sum B+\sum R'=\sum C$ with $|R'|=r$ and $|B|+r\ne|C|$. This gives three tests, each of which only discards impossible branches.

1. A remaining element is never in $\mathrm{Bad}_1(P)$.
2. The $j<k$ elements still to come form an admissible $j$-set, so the largest of them is at least $g(j)$ by $(\ast_j)$.
3. The sums of the two and of the three smallest elements still to come lie in explicit ranges. If such a range is contained in $\mathrm{Bad}_2(P)$ or $\mathrm{Bad}_3(P)$, the branch is dead.

The search with these tests ends with exactly the sets in $(\ast_k)$. $\square$

## Verification

```sh
python3 checks/witness.py               # all k <= 18 in pure Python; WITNESS CHECK PASSED
python3 checks/witness.py --self-test   # brute-force comparison, planted errors; SELF-TEST PASSED
python3 checks/crosscheck.py            # search without tests 2 and 3, C++; CROSSCHECK PASSED
lake build                              # Lean 4.37.1; prints the axioms
```

Times on a busy 12-thread desktop: about half a minute for the first, 10 to 20 s for the second, 1.5 to 3 minutes for the third, and about 30 minutes (4.5 CPU-hours) for Lean.

**Lean.** `Challenge.lean` has the definitions and statements, and `Solution.lean` proves `Erdos875.main_theorem`. The search is run by the Lean kernel itself (`decide +kernel`), and `Soundness.lean` proves that a positive answer implies $(\ast_k)$. The files in `Search/` split the search into cases. They were generated by a program that need not be trusted, because Lean also checks that the cases are complete.

**Crosscheck.** `unpruned.cpp` uses only the first test, and stores ordinary subset sums by size instead of differences. For $k=18$ it visits 335,135,881 nodes and finds the single set $73,\dots,90$.

## Scope and limitations

- **Checked by the Lean kernel:** all four parts of the theorem, including the infinite extension. There is no `sorry`, `native_decide`, Mathlib or added axiom. The axioms used are Lean's standard `propext`, `Classical.choice` and `Quot.sound`.
- **Not claimed:** anything for $N>90$ or $k>18$; any growth or gap bound for infinite sequences; any improvement on the asymptotic results for #874; any classification of the largest sets for $81\le N\le89$.
- **Not new:** the intervals, the formula, its truth for large $N$, and the values through $N=80$.
- **No priority.** On 27 December 2026 we searched Erdős Problem a Day, the pages for #874 and #875 without their comments, Palomar, Formal Conjectures, OEIS, GitHub, arXiv and the papers above.

## AI tools used

Claude Opus 5.6 developed the searches, the Lean formalization and this text. OpenAI Codex (GPT-6) audited an earlier draft. No human has independently verified the work.
