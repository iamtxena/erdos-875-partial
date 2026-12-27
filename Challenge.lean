/-
Erdős Problem #875, finite prefixes. Definitions and statements only. No Mathlib.

A set of positive integers is admissible if finite subsets with equal sums have equal sizes.
#875 asks how slowly an infinite admissible sequence can grow. The statements below determine the
least possible value of the `k`-th term for each `k ≤ 18`. They say nothing about growth or gaps.
-/
namespace Erdos875

/-- `⌊(k+1)²/4⌋`. -/
def g (k : Nat) : Nat := (k + 1) * (k + 1) / 4

/-- A list of distinct numbers is admissible if sublists with equal sums have equal lengths. -/
def Admissible (A : List Nat) : Prop :=
  ∀ B C : List Nat, B.Sublist A → C.Sublist A → B.sum = C.sum → B.length = C.length

/-- `A` lists a `k`-element admissible subset of `[1, N]` in increasing order. -/
structure AdmissibleIn (A : List Nat) (k N : Nat) : Prop where
  increasing : A.Pairwise (· < ·)
  range : ∀ x ∈ A, 1 ≤ x ∧ x ≤ N
  size : A.length = k
  admissible : Admissible A

/-- The problem's sequences: `a 0 < a 1 < ⋯` positive, and finite sums with equal values have equally
many terms. `I` and `J` are the sets of indices of the two sums, in increasing order. -/
structure AdmissibleSeq (a : Nat → Nat) : Prop where
  pos : 1 ≤ a 0
  increasing : ∀ n, a n < a (n + 1)
  sums : ∀ I J : List Nat, I.Pairwise (· < ·) → J.Pairwise (· < ·) →
    (I.map a).sum = (J.map a).sum → I.length = J.length

/-- `[1, N]` has an admissible `k`-subset exactly when `g k ≤ N`. -/
def LeastMaximum (k : Nat) : Prop := ∀ N, (∃ A, AdmissibleIn A k N) ↔ g k ≤ N

/-- `[g k - k + 1, g k]` is the only admissible `k`-subset of `[1, g k]`. -/
def UniqueAtMinimum (k : Nat) : Prop :=
  ∀ A, AdmissibleIn A k (g k) ↔ A = List.range' (g k - k + 1) k

/-- The largest admissible subset of `[1, N]` has `k` elements. -/
def LargestSize (N k : Nat) : Prop :=
  (∃ A, AdmissibleIn A k N) ∧ ∀ A j, AdmissibleIn A j N → j ≤ k

/-- Every admissible sequence has `k`-th term at least `g k`, and equality is attained. -/
def LeastTerm (k : Nat) : Prop :=
  (∀ a, AdmissibleSeq a → g k ≤ a (k - 1)) ∧ ∃ a, AdmissibleSeq a ∧ a (k - 1) = g k

/-- If the `k`-th term is `g k`, the first `k` terms are `g k - k + 1, ..., g k`. -/
def ForcedPrefix (k : Nat) : Prop :=
  ∀ a, AdmissibleSeq a → a (k - 1) = g k → ∀ i, i < k → a i = g k - k + 1 + i

/-- Every admissible sequence has 18th term at least 90; equality is attained, and forces the first
18 terms to be 73, 74, ..., 90. -/
def EighteenthTerm : Prop :=
  (∀ a, AdmissibleSeq a → 90 ≤ a 17 ∧ (a 17 = 90 → ∀ i, i < 18 → a i = 73 + i)) ∧
  ∃ a, AdmissibleSeq a ∧ a 17 = 90

/-- Everything proved in `Solution.lean`. -/
def MainTheorem : Prop :=
  EighteenthTerm ∧
  (∀ k, 1 ≤ k → k ≤ 18 → LeastMaximum k ∧ LeastTerm k) ∧
  (∀ k, 4 ≤ k → k ≤ 18 → UniqueAtMinimum k ∧ ForcedPrefix k) ∧
  (∀ N k, 1 ≤ k → N ≤ 90 → g k ≤ N → N < g (k + 1) → LargestSize N k)

end Erdos875
