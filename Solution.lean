import Challenge
import Finite
import Search.Small
import Search.K14
import Search.K15
import Search.K16
import Search.K17
import Search.K18
/-! Erdős Problem #875, finite prefixes: proofs of the statements in `Challenge.lean`. -/
namespace Erdos875

theorem searchOK : ∀ k, 4 ≤ k → k ≤ 18 → SearchOK k
  | 4, _, _ => search4
  | 5, _, _ => search5
  | 6, _, _ => search6
  | 7, _, _ => search7
  | 8, _, _ => search8
  | 9, _, _ => search9
  | 10, _, _ => search10
  | 11, _, _ => search11
  | 12, _, _ => search12
  | 13, _, _ => search13
  | 14, _, _ => search14
  | 15, _, _ => search15
  | 16, _, _ => search16
  | 17, _, _ => search17
  | 18, _, _ => search18
  | 0, h, _ | 1, h, _ | 2, h, _ | 3, h, _ => by omega
  | n+19, _, h => by omega

theorem low (j : Nat) (h1 : 1 ≤ j) (h2 : j ≤ 18) : Low j := low_all searchOK j h1 h2

theorem least_maximum {k : Nat} (h1 : 1 ≤ k) (h2 : k ≤ 18) : LeastMaximum k := leastMaximum h1 h2 (low k h1 h2)

theorem unique_at_minimum {k : Nat} (h1 : 4 ≤ k) (h2 : k ≤ 18) : UniqueAtMinimum k :=
  uniqueAtMinimum h1 h2 (searchOK k h1 h2) fun j h3 h4 => low j h3 (by omega)

theorem least_term {k : Nat} (h1 : 1 ≤ k) (h2 : k ≤ 18) : LeastTerm k := leastTerm h1 h2 (low k h1 h2)

theorem forced_prefix {k : Nat} (h1 : 4 ≤ k) (h2 : k ≤ 18) : ForcedPrefix k :=
  forcedPrefix h1 (unique_at_minimum h1 h2)

theorem eighteenth_term : EighteenthTerm :=
  ⟨fun a ha => ⟨(least_term (k := 18) (by omega) (by omega)).1 a ha,
     fun h i hi => forced_prefix (k := 18) (by omega) (by omega) a ha h i hi⟩,
   (least_term (k := 18) (by omega) (by omega)).2⟩

theorem main_theorem : MainTheorem :=
  ⟨eighteenth_term, fun _ h1 h2 => ⟨least_maximum h1 h2, least_term h1 h2⟩,
   fun _ h1 h2 => ⟨unique_at_minimum h1 h2, forced_prefix h1 h2⟩,
   fun _ _ h1 hN h2 h3 => largestSize h1 hN low h2 h3⟩

end Erdos875

#print axioms Erdos875.main_theorem
