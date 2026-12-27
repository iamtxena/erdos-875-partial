import Soundness
/-! From the search to the statements of `Challenge.lean`, for one `k` at a time. -/
namespace Erdos875
open List

/-! ### Elements and indices -/

/-- Indices of the elements of `A`, in increasing order. -/
def toIdx (A : List Nat) : List Nat := (A.map fun x => 90 - x).reverse

theorem val_perm {l₁ l₂ : List Nat} (h : l₁.Perm l₂) : val l₁ = val l₂ := (h.map _).sum_nat

theorem val_toIdx : ∀ B : List Nat, (∀ x ∈ B, x ≤ 90) → val (B.map fun x => 90 - x) = B.sum
  | [], _ => rfl
  | b :: B, h => by
    have := val_toIdx B (fun x hx => h x (by simp [hx]))
    have := h b (by simp)
    simp only [map_cons, val_cons, sum_cons]; omega

theorem admI_toIdx {A : List Nat} (h9 : ∀ x ∈ A, x ≤ 90) (hA : Admissible A) : AdmI (toIdx A) := by
  intro B C hB hC e
  have hB' := hB.reverse; have hC' := hC.reverse
  simp only [toIdx, reverse_reverse] at hB' hC'
  obtain ⟨B1, hB1, eB⟩ := sublist_map_iff.1 hB'
  obtain ⟨C1, hC1, eC⟩ := sublist_map_iff.1 hC'
  have h1 : val B = B1.sum := by
    rw [← val_toIdx B1 (fun x hx => h9 x (hB1.subset hx)), ← eB]; exact val_perm (reverse_perm B).symm
  have h2 : val C = C1.sum := by
    rw [← val_toIdx C1 (fun x hx => h9 x (hC1.subset hx)), ← eC]; exact val_perm (reverse_perm C).symm
  have h3 := hA B1 C1 hB1 hC1 (by omega)
  have h4 := congrArg length eB; have h5 := congrArg length eC
  simp at h4 h5; omega

theorem inc_toIdx {A : List Nat} (h9 : ∀ x ∈ A, x ≤ 90) (h : A.Pairwise (· < ·)) : (toIdx A).Pairwise (· < ·) := by
  unfold toIdx
  rw [pairwise_reverse, pairwise_map]
  exact h.imp_of_mem fun {a b} ha hb hab => by have := h9 b hb; omega

theorem le_g (k : Nat) : k ≤ g k := by
  unfold g
  rw [Nat.le_div_iff_mul_le (by omega)]
  have h : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by
    simp only [Nat.add_mul, Nat.mul_add]; omega
  rw [h]
  by_cases h1 : k ≤ 1
  · have : k = 0 ∨ k = 1 := by omega
    rcases this with rfl | rfl <;> simp
  · have := Nat.mul_le_mul_right k (show 2 ≤ k by omega); omega

/-- Lower bound on the largest element, in index form. -/
def Low (j : Nat) : Prop := ∀ x R, (x :: R).length = j → (x :: R).Pairwise (· < ·) → (∀ y ∈ x :: R, y < 90) →
  AdmI (x :: R) → x + g j ≤ 90

theorem AdmI.sub {S R : List Nat} (h : AdmI S) (hR : R.Sublist S) : AdmI R :=
  fun B C hB hC => h B C (hB.trans hR) (hC.trans hR)

theorem ctx {k : Nat} {S : List Nat} (hk : k ≤ 18) (hl : S.length = k) (hs : S.Pairwise (· < ·)) (h9 : ∀ y ∈ S, y < 90)
    (ha : AdmI S) (hlow : ∀ j, 1 ≤ j → j < k → Low j) : Ctx k S :=
  ⟨hs, h9, by omega, ha, fun x R hR hlt => hlow _ (by simp) hlt x R rfl (hs.sublist hR)
    (fun y hy => h9 y (hR.subset hy)) (ha.sub hR)⟩

theorem low1 : Low 1 := by
  intro x R h1 _ h2 _
  have := h2 x (by simp); have : g 1 = 1 := rfl; omega

theorem low2 : Low 2 := by
  intro x R h1 hs h2 _
  match R, h1 with
  | [y], _ =>
    have := h2 y (by simp); have := (pairwise_cons.1 hs).1 y (by simp); have : g 2 = 2 := rfl; omega

theorem low3 : Low 3 := by
  intro x R h1 hs h2 ha
  match R, h1 with
  | [y, z], _ =>
    have h3 := h2 z (by simp)
    have h4 := (pairwise_cons.1 hs).1 y (by simp)
    have h5 := (pairwise_cons.1 (pairwise_cons.1 hs).2).1 z (by simp)
    have h6 : g 3 = 4 := rfl
    by_cases h : x + 4 ≤ 90
    · omega
    · have := ha [x] [y, z] (by simp) (by simp) (by simp only [val_cons, val_nil]; omega)
      simp at this

theorem low_step {k : Nat} (h2 : 2 ≤ k) (hk : k ≤ 18) (hs : SearchOK k) (hlow : ∀ j, 1 ≤ j → j < k → Low j) : Low k := by
  intro x R h1 h3 h4 h5
  have hS := ctx hk h1 h3 h4 h5 hlow
  have hg := g_le k hk
  by_cases hx : x + g k ≤ 90
  · exact hx
  · have hall : ∀ y ∈ x :: R, 90 - g k ≤ y := by
      intro y hy
      rcases mem_cons.1 hy with rfl | hy
      · omega
      · have := (pairwise_cons.1 h3).1 y hy; omega
    have h6 := (hs _ hS h1 hall _ rfl (90 - g k)).2 ⟨by omega, by omega⟩
    rcases mem_cons.1 h6 with h7 | h7
    · omega
    · have := (pairwise_cons.1 h3).1 _ h7; omega

theorem low_all (hs : ∀ j, 4 ≤ j → j ≤ 18 → SearchOK j) : ∀ j, 1 ≤ j → j ≤ 18 → Low j := by
  intro j
  induction j using Nat.strongRecOn with
  | _ j ih =>
    intro h1 h2
    by_cases h : 4 ≤ j
    · exact low_step (by omega) h2 (hs j h h2) fun i hi hij => ih i hij hi (by omega)
    · have : j = 1 ∨ j = 2 ∨ j = 3 := by omega
      rcases this with rfl | rfl | rfl
      · exact low1
      · exact low2
      · exact low3

/-! ### Finite sets -/

theorem le_of_mem_last {A : List Nat} (h : A.Pairwise (· < ·)) (hne : A ≠ []) : ∀ x ∈ A, x ≤ A.getLast hne := by
  intro x hx
  rw [← dropLast_concat_getLast hne] at hx h
  rcases mem_append.1 hx with h1 | h1
  · exact Nat.le_of_lt ((pairwise_append.1 h).2.2 x h1 _ (by simp))
  · simp at h1; omega

theorem lower {k N : Nat} (h1 : 1 ≤ k) (hk : k ≤ 18) (hlow : Low k) {A : List Nat} (hA : AdmissibleIn A k N) : g k ≤ N := by
  by_cases h9 : N ≤ 90
  · have hA9 : ∀ x ∈ A, x ≤ 90 := fun x hx => by have := (hA.range x hx).2; omega
    have hlen : (toIdx A).length = k := by simp [toIdx, hA.size]
    have hinc := inc_toIdx hA9 hA.increasing
    have hadm := admI_toIdx hA9 hA.admissible
    have hr : ∀ y ∈ toIdx A, 90 - N ≤ y ∧ y < 90 := by
      intro y hy
      simp only [toIdx, mem_reverse, mem_map] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      have := hA.range x hx; omega
    match hR : toIdx A with
    | [] => rw [hR] at hlen; simp at hlen; omega
    | x :: R =>
      rw [hR] at hlen hinc hadm hr
      have h3 := hlow x R hlen hinc (fun y hy => (hr y hy).2) hadm
      have := (hr x (by simp)).1; omega
  · have := g_le k hk; omega

theorem sorted_ext : ∀ {A B : List Nat}, A.Pairwise (· < ·) → B.Pairwise (· < ·) → (∀ x, x ∈ A ↔ x ∈ B) → A = B
  | [], [], _, _, _ => rfl
  | [], b :: B, _, _, h => by have := (h b).2 (by simp); simp at this
  | a :: A, [], _, _, h => by have := (h a).1 (by simp); simp at this
  | a :: A, b :: B, hA, hB, h => by
    have h1 := pairwise_cons.1 hA; have h2 := pairwise_cons.1 hB
    have hab : a = b := by
      rcases mem_cons.1 ((h a).1 (by simp)) with e | e
      · exact e
      · rcases mem_cons.1 ((h b).2 (by simp)) with e' | e'
        · exact e'.symm
        · have := h1.1 b e'; have := h2.1 a e; omega
    subst hab
    congr 1
    refine sorted_ext h1.2 h2.2 fun x => ⟨fun hx => ?_, fun hx => ?_⟩
    · rcases mem_cons.1 ((h x).1 (by simp [hx])) with e | e
      · have := h1.1 x hx; omega
      · exact e
    · rcases mem_cons.1 ((h x).2 (by simp [hx])) with e | e
      · have := h2.1 x hx; omega
      · exact e

theorem unique {k : Nat} (h4 : 4 ≤ k) (hk : k ≤ 18) (hs : SearchOK k) (hlow : ∀ j, 1 ≤ j → j < k → Low j)
    {A : List Nat} (hA : AdmissibleIn A k (g k)) : A = range' (g k - k + 1) k := by
  have hg := g_le k hk
  have hkg := le_g k
  have hA9 : ∀ x ∈ A, x ≤ 90 := fun x hx => by have := (hA.range x hx).2; omega
  have hr : ∀ y ∈ toIdx A, 90 - g k ≤ y ∧ y < 90 := by
    intro y hy
    simp only [toIdx, mem_reverse, mem_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    have := hA.range x hx; omega
  have hlen : (toIdx A).length = k := by simp [toIdx, hA.size]
  have hS := ctx hk hlen (inc_toIdx hA9 hA.increasing) (fun y hy => (hr y hy).2) (admI_toIdx hA9 hA.admissible) hlow
  have h5 := hs _ hS hlen (fun y hy => (hr y hy).1) _ rfl
  refine sorted_ext hA.increasing (pairwise_lt_range' ..) fun x => ?_
  rw [mem_range'_1]
  constructor
  · intro hx
    have h6 := (h5 (90 - x)).1 (by simp only [toIdx, mem_reverse, mem_map]; exact ⟨x, hx, rfl⟩)
    have := hA.range x hx; omega
  · intro hx
    have h6 := (h5 (90 - x)).2 (by omega)
    simp only [toIdx, mem_reverse, mem_map] at h6
    obtain ⟨y, hy, e⟩ := h6
    have := hA.range y hy
    rwa [show x = y by omega]

/-! ### Straus's interval -/

/-- Bounds for a sum of `r` distinct elements of `[s, s+k)`. -/
theorem sum_bounds : ∀ (k s : Nat) (B : List Nat), B.Sublist (range' s k) →
    B.length * (2 * s + B.length) ≤ 2 * B.sum + B.length ∧ 2 * B.sum + B.length * B.length + B.length ≤ B.length * (2 * (s + k))
  | 0, s, B, h => by simp at h; subst h; simp
  | k+1, s, B, h => by
    rw [range'_succ] at h
    cases h with
    | cons _ h =>
      obtain ⟨h1, h2⟩ := sum_bounds k (s+1) B h
      have e1 : B.length * (2 * (s+1) + B.length) = B.length * (2 * s + B.length) + 2 * B.length := by
        rw [show 2 * (s+1) + B.length = (2 * s + B.length) + 2 by omega, Nat.mul_add]; omega
      rw [show s + 1 + k = s + (k+1) by omega] at h2
      exact ⟨by omega, h2⟩
    | cons_cons _ h =>
      rename_i B
      obtain ⟨h1, h2⟩ := sum_bounds k (s+1) B h
      have hl : B.length ≤ k := by simpa using h.length_le
      simp only [length_cons, sum_cons]
      generalize B.length = r at *
      generalize B.sum = t at *
      have e1 : (r+1) * (2 * s + (r+1)) = r * (2 * (s+1) + r) + 2 * s + 1 := by
        rw [show 2 * (s+1) + r = (2 * s + (r + 1)) + 1 by omega, Nat.add_mul, Nat.mul_add r _ 1]; omega
      have e2 : (r+1) * (2 * (s+(k+1))) = r * (2 * (s+1+k)) + 2 * (s+(k+1)) := by
        rw [show s + (k+1) = s + 1 + k by omega, Nat.add_mul]; omega
      have e3 : (r+1) * (r+1) = r * r + 2 * r + 1 := by simp only [Nat.add_mul, Nat.mul_add]; omega
      omega

theorem interval_lt {k r r' : Nat} (h : r < r') (hr : r' ≤ k) {B C : List Nat}
    (hB : B.Sublist (range' (g k - k + 1) k)) (hC : C.Sublist (range' (g k - k + 1) k)) (eB : B.length = r)
    (eC : C.length = r') : B.sum < C.sum := by
  obtain ⟨-, h2⟩ := sum_bounds _ _ _ hB
  obtain ⟨h1, -⟩ := sum_bounds _ _ _ hC
  rw [eB] at h2; rw [eC] at h1
  have hkg := le_g k
  -- write s for the first element; the claim is s > r (k - 1 - r)
  have h4 : 4 * g k + 1 ≥ (k+1) * (k+1) := by
    unfold g
    have h5 := Nat.div_add_mod ((k+1) * (k+1)) 4
    have h6 : (k+1) * (k+1) % 4 ≤ 1 := by
      rw [Nat.mul_mod]
      have : (k+1) % 4 < 4 := Nat.mod_lt _ (by omega)
      generalize (k+1) % 4 = t at *
      have : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> simp
    omega
  generalize hs : g k - k + 1 = s at *
  have h7 : 4 * s + 4 * k ≥ (k+1) * (k+1) + 3 := by omega
  obtain ⟨d, rfl⟩ : ∃ d, r' = r + 1 + d := ⟨r' - (r+1), by omega⟩
  obtain ⟨t, rfl⟩ : ∃ t, k = r + 1 + d + t := ⟨k - (r+1+d), by omega⟩
  -- (d + t - r)² ≥ 0 in natural numbers
  have h8 : 4 * (r * (d + t)) ≤ (r + (d + t)) * (r + (d + t)) := by
    rcases Nat.le_total r (d + t) with h | h
    · obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le h
      rw [hu]; simp only [Nat.add_mul, Nat.mul_add, Nat.mul_comm u r]; omega
    · obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le h
      generalize d + t = w at *
      subst hu; simp only [Nat.add_mul, Nat.mul_add, Nat.mul_comm u w]; omega
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul, Nat.mul_comm d r, Nat.mul_comm t r, Nat.mul_comm t d,
    Nat.mul_left_comm r 2, Nat.mul_left_comm d 2] at *
  have : 0 ≤ d * s := Nat.zero_le _
  omega

theorem interval_admissible (k : Nat) : AdmissibleIn (range' (g k - k + 1) k) k (g k) where
  increasing := pairwise_lt_range' ..
  range x hx := by have := le_g k; rw [mem_range'_1] at hx; omega
  size := by simp
  admissible B C hB hC e := by
    have h1 : B.length ≤ k := by simpa using hB.length_le
    have h2 : C.length ≤ k := by simpa using hC.length_le
    rcases Nat.lt_trichotomy B.length C.length with h | h | h
    · have := interval_lt h h2 hB hC rfl rfl; omega
    · exact h
    · have := interval_lt h h1 hC hB rfl rfl; omega

/-! ### Infinite sequences -/

/-- Append one plus the sum of all earlier terms, starting from the interval. -/
def ext (k : Nat) : Nat → Nat × Nat
  | 0 => (g k - k + 1, g k - k + 1)
  | n+1 => let p := ext k n
    let x := if n + 1 < k then g k - k + 1 + (n + 1) else p.2 + 1
    (x, p.2 + x)

def seq (k n : Nat) : Nat := (ext k n).1

theorem sum_map_range_succ (a : Nat → Nat) (n : Nat) : ((range (n+1)).map a).sum = ((range n).map a).sum + a n := by
  rw [range_succ]; simp

theorem ext_snd (k n : Nat) : (ext k n).2 = ((range (n+1)).map (seq k)).sum := by
  induction n with
  | zero => simp [ext, seq]
  | succ n ih => rw [sum_map_range_succ, ← ih]; rfl

theorem seq_small {k n : Nat} (h : n < k) : seq k n = g k - k + 1 + n := by
  cases n with
  | zero => rfl
  | succ n => simp [seq, ext, h]

theorem seq_big {k n : Nat} (h : k ≤ n) (h1 : 1 ≤ k) : seq k n = ((range n).map (seq k)).sum + 1 := by
  cases n with
  | zero => omega
  | succ n =>
    rw [← ext_snd]
    show (if n + 1 < k then _ else (ext k n).2 + 1) = _
    rw [ite_eq_right (by omega)]

theorem sum_sublist {A B : List Nat} (h : A.Sublist B) : A.sum ≤ B.sum := by
  induction h with
  | slnil => simp
  | cons a _ ih => simp; omega
  | cons_cons a _ ih => simp; omega

/-- Prefixes of the sequence are admissible. -/
theorem seq_prefix {k : Nat} (h1 : 1 ≤ k) : ∀ n, k ≤ n → Admissible ((range n).map (seq k)) := by
  intro n hn
  induction hn with
  | refl =>
    have : (range k).map (seq k) = range' (g k - k + 1) k := by
      rw [range'_eq_map_range]; exact map_congr_left fun i hi => seq_small (mem_range.1 hi)
    rw [this]; exact (interval_admissible k).admissible
  | @step n hn ih =>
    rw [range_succ, map_append]
    intro B C hB hC e
    obtain ⟨B1, B2, rfl, hB1, hB2⟩ := sublist_append_iff.1 hB
    obtain ⟨C1, C2, rfl, hC1, hC2⟩ := sublist_append_iff.1 hC
    have b1 := sum_sublist hB1; have c1 := sum_sublist hC1
    have hx := seq_big hn h1
    have two : ∀ D : List Nat, D.Sublist ([n].map (seq k)) → D = [] ∨ D = [seq k n] := by
      intro D h
      cases h with
      | cons _ h => left; simpa using h
      | cons_cons _ h => right; simp at h; simp [h]
    rcases two _ hB2 with rfl | rfl <;> rcases two _ hC2 with rfl | rfl <;> simp only [append_nil, sum_append, sum_cons, sum_nil, length_append] at e ⊢
    · exact ih _ _ hB1 hC1 e
    · omega
    · omega
    · rw [ih _ _ hB1 hC1 (by omega)]

theorem sublist_range {I : List Nat} (h : I.Pairwise (· < ·)) {n : Nat} (hn : ∀ i ∈ I, i < n) : I.Sublist (range n) := by
  induction n generalizing I with
  | zero => cases I with
    | nil => simp
    | cons a I => exact absurd (hn a (by simp)) (by omega)
  | succ n ih =>
    rw [range_succ]
    by_cases hI : I = []
    · subst hI; exact nil_sublist _
    · have h1 := dropLast_concat_getLast hI
      have h2 := le_of_mem_last h hI
      by_cases h3 : I.getLast hI = n
      · rw [← h1, h3]
        refine (ih (h.sublist (dropLast_sublist I)) ?_).append (Sublist.refl _)
        intro i hi
        rw [← h1] at h
        have := (pairwise_append.1 h).2.2 i hi _ (mem_singleton_self _); omega
      · refine (ih h ?_).trans (sublist_append_left ..)
        intro i hi
        have := hn _ (getLast_mem hI); have := h2 i hi; omega

theorem exists_bound (I : List Nat) : ∃ n, ∀ i ∈ I, i < n := by
  induction I with
  | nil => exact ⟨0, by simp⟩
  | cons a I ih =>
    obtain ⟨n, hn⟩ := ih
    refine ⟨max n (a+1), fun i hi => ?_⟩
    rcases mem_cons.1 hi with rfl | hi
    · omega
    · have := hn i hi; omega

theorem seq_admissible {k : Nat} (h1 : 1 ≤ k) : AdmissibleSeq (seq k) where
  pos := by rw [seq_small (by omega)]; omega
  increasing n := by
    by_cases h : n + 1 < k
    · rw [seq_small h, seq_small (by omega)]; omega
    · rw [seq_big (n := n+1) (by omega) h1, sum_map_range_succ]; omega
  sums I J hI hJ e := by
    obtain ⟨n, hn⟩ := exists_bound (I ++ J)
    have h2 := seq_prefix h1 (max n k) (by omega)
    have := h2 (I.map (seq k)) (J.map (seq k))
      ((sublist_range hI fun i hi => by have := hn i (by simp [hi]); omega).map _)
      ((sublist_range hJ fun i hi => by have := hn i (by simp [hi]); omega).map _) e
    simpa using this

theorem AdmissibleSeq.mono {a : Nat → Nat} (h : AdmissibleSeq a) {i j : Nat} (hij : i < j) : a i < a j := by
  induction hij with
  | refl => exact h.increasing i
  | @step j _ ih => exact Nat.lt_trans ih (h.increasing j)

theorem AdmissibleSeq.prefix {a : Nat → Nat} (h : AdmissibleSeq a) {k : Nat} (hk : 1 ≤ k) :
    AdmissibleIn ((range k).map a) k (a (k-1)) where
  increasing := pairwise_map.2 ((pairwise_lt_range (n := k)).imp fun h' => h.mono h')
  range x hx := by
    obtain ⟨i, hi, rfl⟩ := mem_map.1 hx
    have hi := mem_range.1 hi
    have h0 := h.pos
    constructor
    · rcases Nat.eq_zero_or_pos i with rfl | hp
      · exact h0
      · have := h.mono hp; omega
    · rcases Nat.lt_or_ge i (k-1) with h' | h'
      · exact Nat.le_of_lt (h.mono h')
      · rw [show i = k - 1 by omega]; exact Nat.le_refl _
  size := by simp
  admissible B C hB hC e := by
    obtain ⟨I, hI, rfl⟩ := sublist_map_iff.1 hB
    obtain ⟨J, hJ, rfl⟩ := sublist_map_iff.1 hC
    have := h.sums I J ((pairwise_lt_range (n := k)).sublist hI) ((pairwise_lt_range (n := k)).sublist hJ) e
    simpa using this

/-! ### The statements, given the searches up to `K` -/

theorem leastMaximum {k : Nat} (h1 : 1 ≤ k) (hk : k ≤ 18) (hlow : Low k) : LeastMaximum k := by
  intro N
  refine ⟨fun ⟨A, hA⟩ => lower h1 hk hlow hA, fun h => ⟨range' (g k - k + 1) k, ?_⟩⟩
  have := interval_admissible k
  exact ⟨this.increasing, fun x hx => ⟨(this.range x hx).1, Nat.le_trans (this.range x hx).2 h⟩, this.size, this.admissible⟩

theorem uniqueAtMinimum {k : Nat} (h4 : 4 ≤ k) (hk : k ≤ 18) (hs : SearchOK k) (hlow : ∀ j, 1 ≤ j → j < k → Low j) :
    UniqueAtMinimum k :=
  fun _ => ⟨unique h4 hk hs hlow, fun h => h ▸ interval_admissible k⟩

theorem leastTerm {k : Nat} (h1 : 1 ≤ k) (hk : k ≤ 18) (hlow : Low k) : LeastTerm k :=
  ⟨fun _ ha => lower h1 hk hlow (ha.prefix h1),
   seq k, seq_admissible h1, by rw [seq_small (by omega)]; have := le_g k; omega⟩

theorem forcedPrefix {k : Nat} (h4 : 4 ≤ k) (hu : UniqueAtMinimum k) : ForcedPrefix k := by
  intro a ha e i hi
  have h1 := (hu _).1 (e ▸ ha.prefix (by omega))
  have h2 := congrArg (·[i]?) h1
  simpa [hi] using h2

theorem AdmissibleIn.sub {A B : List Nat} {j N M : Nat} (h : AdmissibleIn A j N) (hB : B.Sublist A)
    (hM : ∀ x ∈ B, x ≤ M) : AdmissibleIn B B.length M :=
  ⟨h.increasing.sublist hB, fun x hx => ⟨(h.range x (hB.subset hx)).1, hM x hx⟩, rfl,
   fun _ _ hC hD => h.admissible _ _ (hC.trans hB) (hD.trans hB)⟩

theorem largestSize {N k : Nat} (h1 : 1 ≤ k) (hN : N ≤ 90) (hlow : ∀ j, 1 ≤ j → j ≤ 18 → Low j) (h2 : g k ≤ N)
    (h3 : N < g (k + 1)) : LargestSize N k := by
  have hk : k ≤ 18 := by
    rcases Nat.lt_or_ge 18 k with h | h
    · have : g 19 ≤ g k := g_mono h
      have : g 19 = 100 := rfl
      omega
    · exact h
  refine ⟨(leastMaximum h1 hk (hlow k h1 hk) N).2 h2, fun A j hA => ?_⟩
  rcases Nat.lt_or_ge k j with h | h
  · exfalso
    by_cases h18 : k + 1 ≤ 18
    · have h4 := hA.sub (take_sublist (k+1) A) (fun x hx => (hA.range x ((take_sublist ..).subset hx)).2)
      have h5 : (A.take (k+1)).length = k + 1 := by rw [length_take, hA.size]; omega
      rw [h5] at h4
      have := lower (by omega) h18 (hlow _ (by omega) h18) h4; omega
    · have hl := hA.size
      have hd : A = A.take 18 ++ A[18] :: A.drop 19 := by
        rw [← drop_eq_getElem_cons (by omega), take_append_drop]
      have h6 := hA.increasing; rw [hd, pairwise_append] at h6
      have h7 := (hA.range A[18] (getElem_mem _)).2
      have h4 := hA.sub (M := 89) (take_sublist 18 A) (fun x hx => by
        have := h6.2.2 x hx _ (mem_cons_self ..); omega)
      have h5 : (A.take 18).length = 18 := by rw [length_take]; omega
      rw [h5] at h4
      have := lower (by omega) (by omega) (hlow 18 (by omega) (by omega)) h4
      have : g 18 = 90 := rfl
      omega
  · exact h

end Erdos875
