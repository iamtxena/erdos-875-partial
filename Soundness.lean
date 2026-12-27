import Checker
/-! Soundness of the search program in `Checker.lean`. -/
namespace Erdos875
open List

/-! ### Lists of indices -/

def val (l : List Nat) : Nat := (l.map fun i => 90 - i).sum
def wt (l : List Nat) : Nat := (l.map fun i => 2090 - i).sum

@[simp] theorem val_nil : val [] = 0 := rfl
@[simp] theorem wt_nil : wt [] = 0 := rfl
@[simp] theorem val_cons (a l) : val (a :: l) = (90 - a) + val l := by simp [val]
@[simp] theorem wt_cons (a l) : wt (a :: l) = (2090 - a) + wt l := by simp [wt]
@[simp] theorem val_append (a b) : val (a ++ b) = val a + val b := by simp [val]
@[simp] theorem wt_append (a b) : wt (a ++ b) = wt a + wt b := by simp [wt]

theorem wt_eq : ∀ l : List Nat, (∀ x ∈ l, x < 90) → wt l = 2000 * l.length + val l
  | [], _ => rfl
  | a :: l, h => by
    have h1 := wt_eq l (fun x hx => h x (by simp [hx]))
    have h2 := h a (by simp)
    simp only [wt_cons, val_cons, h1, length_cons]; omega

theorem val_le : ∀ l : List Nat, val l ≤ 90 * l.length
  | [] => by simp
  | a :: l => by have := val_le l; simp only [val_cons, length_cons]; omega

/-- Admissibility of a set of elements given by its indices. -/
def AdmI (S : List Nat) : Prop :=
  ∀ B C : List Nat, B.Sublist S → C.Sublist S → val B = val C → B.length = C.length

structure Ctx (k : Nat) (S : List Nat) : Prop where
  inc : S.Pairwise (· < ·)
  lt : ∀ x ∈ S, x < 90
  len : S.length ≤ 18
  adm : AdmI S
  th : ∀ x R, (x :: R).Sublist S → (x :: R).length < k → x + g (x :: R).length ≤ 90

/-! ### Bit facts -/

theorem force_eq (n k) : force n k = k n := by cases n <;> rfl

theorem lor_t (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or a b i
theorem land_t (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and a b i
theorem shr_t (a s i : Nat) : (Nat.shiftRight a s).testBit i = a.testBit (s + i) := Nat.testBit_shiftRight a
theorem shl_t (a s i : Nat) : (Nat.shiftLeft a s).testBit i = (decide (i ≥ s) && a.testBit (i - s)) := Nat.testBit_shiftLeft a
theorem divp_t (a s i : Nat) : (Nat.div a (2 ^ s)).testBit i = a.testBit (i + s) := Nat.testBit_div_two_pow a i
theorem mulp_t (a s i : Nat) : (Nat.mul a (2 ^ s)).testBit i = (decide (i ≥ s) && a.testBit (i - s)) :=
  Nat.testBit_mul_two_pow a i s
theorem modp_t (a s i : Nat) : (Nat.mod a (Nat.pow 2 s)).testBit i = (decide (i < s) && a.testBit i) :=
  Nat.testBit_mod_two_pow a s i

theorem win_t (F s i : Nat) (h : i < 450) : (win F s).testBit i = !F.testBit (s + i) := by
  have h2 : Nat.mod (Nat.shiftRight F s) (Nat.pow 2 450) < 2 ^ 450 := Nat.mod_lt _ (Nat.two_pow_pos _)
  have h1 := Nat.testBit_two_pow_sub_succ h2 i
  have h3 : (win F s).testBit i = (decide (i < 450) && !(Nat.mod (Nat.shiftRight F s) (Nat.pow 2 450)).testBit i) := h1
  rw [h3, modp_t, shr_t]; simp [h]

theorem ne_zero_of_bit {c i : Nat} (h : c.testBit i = true) : c ≠ 0 := by
  rintro rfl; simp at h

/-- Lowest set bit. -/
theorem low_bit : ∀ c : Nat, c ≠ 0 → ∃ l, c.testBit l = true ∧ (∀ i, c.testBit i = true → l ≤ i) ∧
    (∀ i, (c &&& (c - 1)).testBit i = (c.testBit i && decide (i ≠ l))) ∧ c - (c &&& (c - 1)) = 2 ^ l := by
  intro c
  induction c using Nat.strongRecOn with
  | _ c ih =>
    intro hc
    rcases Nat.mod_two_eq_zero_or_one c with h | h
    · have hpos : c / 2 ≠ 0 := by omega
      obtain ⟨l, h1, h2, h3, h4⟩ := ih (c / 2) (by omega) hpos
      have key : c &&& (c - 1) = 2 * (c / 2 &&& (c / 2 - 1)) := by
        apply Nat.eq_of_testBit_eq
        intro i
        cases i with
        | zero => simp [h]
        | succ i =>
          rw [Nat.testBit_and, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ, show 2 * (c / 2 &&& (c / 2 - 1)) / 2 = (c / 2 &&& (c / 2 - 1)) by omega,
            show (c - 1) / 2 = c / 2 - 1 by omega, Nat.testBit_and]
      refine ⟨l + 1, by rw [Nat.testBit_succ]; exact h1, ?_, ?_, ?_⟩
      · intro i hi
        cases i with
        | zero => simp [h] at hi
        | succ i => rw [Nat.testBit_succ] at hi; have := h2 i hi; omega
      · intro i
        rw [key]
        cases i with
        | zero => simp [h]
        | succ i =>
          rw [Nat.testBit_succ, Nat.testBit_succ, show 2 * (c / 2 &&& (c / 2 - 1)) / 2 = (c / 2 &&& (c / 2 - 1)) by omega, h3]
          simp
      · rw [key, Nat.pow_succ]; have : (c / 2 &&& (c / 2 - 1)) ≤ c / 2 := Nat.and_le_left; omega
    · have key : c &&& (c - 1) = c - 1 := by
        apply Nat.eq_of_testBit_eq
        intro i
        cases i with
        | zero => simp [h]
        | succ i =>
          rw [Nat.testBit_and, Nat.testBit_succ, Nat.testBit_succ, show (c - 1) / 2 = c / 2 by omega, Bool.and_self]
      refine ⟨0, by simp [h], fun _ _ => Nat.zero_le _, ?_, ?_⟩
      · intro i
        rw [key]
        cases i with
        | zero => simp; omega
        | succ i => rw [Nat.testBit_succ, Nat.testBit_succ, show (c - 1) / 2 = c / 2 by omega]; simp
      · rw [key]; simp; omega

def clr (c : Nat) : Nat := c &&& (c - 1)

/-! ### Sorted lists of candidates -/

def SubB (L : List Nat) (c : Nat) : Prop := ∀ y ∈ L, c.testBit y = true

/-- Removing the lowest candidate keeps all but possibly the first element of the list. -/
theorem SubB.clr_tail {y L c} (h : SubB (y :: L) c) (hs : (y :: L).Pairwise (· < ·)) : SubB L (clr c) := by
  have hy := h y (by simp)
  obtain ⟨l, _, h2, h3, _⟩ := low_bit c (ne_zero_of_bit hy)
  intro z hz
  have h4 := h2 y hy
  have h5 := (pairwise_cons.1 hs).1 z hz
  unfold clr; rw [h3, h z (by simp [hz])]; simp; omega

theorem walk_sound : ∀ (n : Nat) (k : Nat → Bool) (c : Nat) (L : List Nat), n < L.length → SubB L c →
    L.Pairwise (· < ·) → walk n k c = true → k (Nat.repeat clr n c) = true ∧ SubB (L.drop n) (Nat.repeat clr n c)
  | 0, k, c, L, _, h, _, hw => ⟨hw, by simpa [Nat.repeat] using h⟩
  | n+1, k, c, y :: L, hl, h, hs, hw => by
    have hc := ne_zero_of_bit (h y (by simp))
    obtain ⟨m, rfl⟩ : ∃ m, c = m + 1 := ⟨c - 1, by omega⟩
    have hw' : walk n k (clr (m+1)) = true := hw
    have := walk_sound n k _ L (by simpa using hl) (h.clr_tail hs) (pairwise_cons.1 hs).2 hw'
    have e : ∀ n c, Nat.repeat clr n (clr c) = Nat.repeat clr (n+1) c := by
      intro n; induction n with
      | zero => intro c; rfl
      | succ n ih => intro c; show clr (Nat.repeat clr n (clr c)) = _; rw [ih]; rfl
    rw [e] at this
    simpa using this

theorem repeat_clr (n c) : Nat.repeat clr n (clr c) = clr (Nat.repeat clr n c) := by
  induction n with
  | zero => rfl
  | succ n ih => show clr _ = _; rw [ih]; rfl

theorem pop_sound {k : Nat → Nat → Bool} {c : Nat} (hc : c ≠ 0) (h : pop k c = true) :
    ∃ l, c.testBit l = true ∧ (∀ i, c.testBit i = true → l ≤ i) ∧
      (∀ i, (clr c).testBit i = (c.testBit i && decide (i ≠ l))) ∧ k (2 ^ l) (clr c) = true := by
  obtain ⟨m, rfl⟩ : ∃ m, c = m + 1 := ⟨c - 1, by omega⟩
  obtain ⟨l, h1, h2, h3, h4⟩ := low_bit (m+1) hc
  refine ⟨l, h1, h2, h3, ?_⟩
  have h5 : force (clr (m+1)) (fun d => force (Nat.sub (m+1) d) fun p => k p d) = true := h
  rw [force_eq, force_eq] at h5
  have h6 : Nat.sub (m+1) (clr (m+1)) = 2 ^ l := h4
  rwa [h6] at h5

theorem last_sound : ∀ (fuel : Nat) (k : Nat → Bool) (c : Nat), c ≠ 0 → last fuel k c (clr c) = true →
    ∃ M, k (2 ^ M) = true ∧ ∀ i, c.testBit i = true → i ≤ M
  | 0, _, _, _, h => by cases h
  | fuel+1, k, c, hc, h => by
    obtain ⟨l, h1, h2, h3, h4⟩ := low_bit c hc
    by_cases hd : clr c = 0
    · rw [hd] at h
      have h5 : k c = true := h
      have h6 : c = 2 ^ l := by unfold clr at hd; rw [hd] at h4; simpa using h4
      refine ⟨l, h6 ▸ h5, fun i hi => ?_⟩
      have := h3 i
      rw [show c &&& (c-1) = 0 from hd, hi] at this
      simp at this; omega
    · obtain ⟨m, hm⟩ : ∃ m, clr c = m + 1 := ⟨clr c - 1, by omega⟩
      rw [hm] at h
      have h5 : last fuel k (m+1) (clr (m+1)) = true := h
      rw [← hm] at h5
      obtain ⟨M, h6, h7⟩ := last_sound fuel k (clr c) hd h5
      refine ⟨M, h6, fun i hi => ?_⟩
      by_cases hil : i = l
      · obtain ⟨j, hj⟩ := Nat.exists_testBit_of_ne_zero hd
        have h8 := h7 j hj
        have h9 : (clr c).testBit j = _ := h3 j
        rw [hj] at h9
        have h10 : c.testBit j = true := by
          revert h9; cases c.testBit j <;> simp
        have := h2 j h10; omega
      · apply h7; unfold clr; rw [h3, hi]; simp [hil]

/-! ### Signed sums -/

/-- Every bit of `T` is a signed sum of elements of `L`. -/
def Snd (T : Nat) (L : List Nat) : Prop :=
  ∀ i, T.testBit i = true → ∃ B C : List Nat, B.Sublist L ∧ C.Sublist L ∧ i + wt B = 16900 + wt C

theorem snd_nil : Snd (2 ^ 16900) [] := by
  intro i hi
  rw [Nat.testBit_two_pow] at hi
  exact ⟨[], [], by simp, by simp, by simpa using (of_decide_eq_true hi).symm⟩

theorem snd_grow {T L x} (hx : x < 90) (h : Snd T L) : Snd (grow T (2 ^ x)) (L ++ [x]) := by
  intro i hi
  unfold grow at hi
  rw [modp_t, lor_t, lor_t, divp_t, shr_t, mulp_t, shl_t] at hi
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hi
  have ext : ∀ {B : List Nat}, B.Sublist L → B.Sublist (L ++ [x]) := fun hB => hB.trans (sublist_append_left ..)
  obtain ⟨-, (hi | ⟨h1, hi⟩) | ⟨h1, hi⟩⟩ := hi
  · obtain ⟨B, C, hB, hC, e⟩ := h i hi
    exact ⟨B, C, ext hB, ext hC, e⟩
  · obtain ⟨B, C, hB, hC, e⟩ := h _ hi
    refine ⟨B, C ++ [x], ext hB, hC.append (Sublist.refl _), ?_⟩
    simp only [wt_append, wt_cons, wt_nil]; omega
  · obtain ⟨B, C, hB, hC, e⟩ := h _ hi
    refine ⟨B ++ [x], C, hB.append (Sublist.refl _), ext hC, ?_⟩
    simp only [wt_append, wt_cons, wt_nil]; omega

theorem dn_ex {P : Nat → Prop} {s T : Nat} (h : ∀ i, T.testBit i = true → P i) (hP : ∀ i, P (s + i) → P i) :
    ∀ i, (dn s T).testBit i = true → P i := by
  intro i hi
  unfold dn at hi
  rw [lor_t, shr_t, Bool.or_eq_true] at hi
  exact hi.elim (h i) (fun h' => hP i (h _ h'))

theorem up_ex {P : Nat → Prop} {s T : Nat} (h : ∀ i, T.testBit i = true → P i) (hP : ∀ i, i ≥ s → P (i - s) → P i) :
    ∀ i, (up s T).testBit i = true → P i := by
  intro i hi
  unfold up at hi
  rw [lor_t, shl_t, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hi
  exact hi.elim (h i) (fun h' => hP i h'.1 (h _ h'.2))

theorem others_ex {T i : Nat} (h : (others T).testBit i = true) :
    ∃ j n, 1 ≤ j ∧ T.testBit n = true ∧ (n = i + 2000 * j ∨ i = n + 2000 * j) := by
  unfold others at h
  rw [lor_t, Bool.or_eq_true] at h
  rcases h with h | h
  · obtain ⟨j, hj, h⟩ : ∃ j, 1 ≤ j ∧ T.testBit (i + 2000 * j) = true := by
      revert i
      have step : ∀ t i, (∃ j, 1 ≤ j ∧ T.testBit (2000 * t + i + 2000 * j) = true) →
          ∃ j, 1 ≤ j ∧ T.testBit (i + 2000 * j) = true := by
        rintro t i ⟨j, hj, h⟩
        exact ⟨j + t, by omega, by rwa [show i + 2000 * (j + t) = 2000 * t + i + 2000 * j by omega]⟩
      refine dn_ex (dn_ex (dn_ex (dn_ex ?_ (step 1)) (step 2)) (step 4)) (step 8)
      intro i h; rw [shr_t] at h
      exact ⟨1, by omega, by rwa [show i + 2000 * 1 = 2000 + i by omega]⟩
    exact ⟨j, _, hj, h, .inl rfl⟩
  · obtain ⟨j, hj, h1, h⟩ : ∃ j, 1 ≤ j ∧ 2000 * j ≤ i ∧ T.testBit (i - 2000 * j) = true := by
      revert i
      have step : ∀ t i, i ≥ 2000 * t → (∃ j, 1 ≤ j ∧ 2000 * j ≤ i - 2000 * t ∧ T.testBit (i - 2000 * t - 2000 * j) = true) →
          ∃ j, 1 ≤ j ∧ 2000 * j ≤ i ∧ T.testBit (i - 2000 * j) = true := by
        rintro t i hi ⟨j, hj, h1, h⟩
        exact ⟨j + t, by omega, by omega, by rwa [show i - 2000 * (j + t) = i - 2000 * t - 2000 * j by omega]⟩
      refine up_ex (up_ex (up_ex ?_ (step 1)) (step 2)) (step 4)
      intro i h
      rw [shl_t, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨1, by omega, by omega, h.2⟩
    exact ⟨j, _, hj, h, .inr (by omega)⟩

variable {k : Nat} {S : List Nat}

/-- A sum that really occurs is never marked as realised with a wrong cardinality. -/
theorem key (hS : Ctx k S) {T : Nat} {Pl Rl U V : List Nat} (e : S = Pl ++ Rl) (hT : Snd T Pl)
    (hU : U.Sublist Rl) (hV : V.Sublist Rl) {n : Nat} (hn : n + wt U = 16900 + wt V) :
    (others T).testBit n = false := by
  cases hb : (others T).testBit n with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨j, m, hj, hm, hjm⟩ := others_ex hb
    obtain ⟨B, C, hB, hC, hBC⟩ := hT m hm
    have h1 : (B ++ V).Sublist S := e ▸ hB.append hV
    have h2 : (C ++ U).Sublist S := e ▸ hC.append hU
    have w1 := wt_eq _ (fun x hx => hS.lt x (h1.subset hx))
    have w2 := wt_eq _ (fun x hx => hS.lt x (h2.subset hx))
    have v1 := val_le (B ++ V)
    have v2 := val_le (C ++ U)
    have l1 := Nat.le_trans h1.length_le hS.len
    have l2 := Nat.le_trans h2.length_le hS.len
    have l3 := hS.adm _ _ h1 h2
    rw [wt_append] at w1 w2
    generalize (B ++ V).length = b at *
    generalize (C ++ U).length = c at *
    generalize val (B ++ V) = vb at *
    generalize val (C ++ U) = vc at *
    rcases hjm with h | h
    · have : b + j = c := by omega
      have := l3 (by omega); omega
    · have : c + j = b := by omega
      have := l3 (by omega); omega

/-! ### One pick -/

theorem both_t (N A B x i : Nat) : (both N A B (2 ^ x)).testBit i =
    (A.testBit i && (decide (90 + i ≥ x) && N.testBit (90 + i - x)) && B.testBit (i + x)) := by
  unfold both
  rw [land_t, land_t, divp_t, shr_t, mulp_t]

structure Wins (T N0 N1 N2 A2 A3 A4 : Nat) : Prop where
  n0 : N0 = win (others T) 16810
  n1 : N1 = win (others T) 14720
  n2 : N2 = win (others T) 12630
  a2 : A2 = Nat.shiftRight N2 90
  a3 : A3 = Nat.shiftRight (win (others T) 10540) 90
  a4 : A4 = Nat.shiftRight (win (others T) 8450) 90

variable {T N0 N1 N2 A2 A3 A4 : Nat} {Pl Rl : List Nat} {x : Nat}

theorem lt_of_mem (hS : Ctx k S) (e : S = Pl ++ x :: Rl) : x < 90 ∧ ∀ y ∈ Rl, y < 90 :=
  ⟨hS.lt x (by simp [e]), fun y hy => hS.lt y (by simp [e, hy])⟩

theorem row_sound (hS : Ctx k S) (e : S = Pl ++ x :: Rl) (hT : Snd T Pl) (w : Wins T N0 N1 N2 A2 A3 A4)
    {c : Nat} (hc : SubB Rl c) : SubB Rl (both N0 c A2 (2 ^ x)) := by
  intro y hy
  obtain ⟨hx, hl⟩ := lt_of_mem hS e
  have hy9 := hl y hy
  have s1 : [y].Sublist Rl := singleton_sublist.2 hy
  rw [both_t, hc y hy, w.n0, w.a2, w.n2, shr_t, win_t _ _ _ (by omega), win_t _ _ _ (by omega),
    key hS e hT (s1.cons x) (singleton_sublist.2 (mem_cons_self ..) : [x].Sublist (x :: Rl))
      (by simp only [wt_cons, wt_nil]; omega),
    key hS e hT (s1.cons_cons x) (nil_sublist _) (by simp only [wt_cons, wt_nil]; omega)]
  simp; omega

/-- A nonzero test, for a set bit of index `j` with `2^lo ≤ 2^j < 2^hi`. -/
theorem range_ne_zero {X lo hi j : Nat} (h : X.testBit j = true) (h1 : lo ≤ j) (h2 : j < hi) :
    Nat.div (Nat.mod X (2 ^ hi)) (2 ^ lo) ≠ 0 := by
  apply ne_zero_of_bit (i := j - lo)
  rw [divp_t]
  have : (Nat.mod X (Nat.pow 2 hi)).testBit j = true := by rw [modp_t, h]; simp [h2]
  rwa [show j - lo + lo = j by omega]

theorem t2_sound (hS : Ctx k S) (hT : Snd T Pl) (w : Wins T N0 N1 N2 A2 A3 A4) {y1 y2 y3 a b c M : Nat}
    {go : Bool} {R0 : List Nat} (e : S = Pl ++ x :: (R0 ++ [y1, y2, y3]))
    (h12 : y1 < y2) (h23 : y2 < y3) (ha : a ≤ y1) (hb : b ≤ y2) (hc : c ≤ y3) (hM : y3 ≤ M)
    (h : t2 go N1 N2 A2 A3 A4 (2 ^ x) (2 ^ a) (2 ^ b) (2 ^ c) (2 ^ M) = true) : go = true := by
  obtain ⟨hx, hl⟩ := lt_of_mem hS e
  have h1 := hl y1 (by simp)
  have h2 := hl y2 (by simp)
  have h3 := hl y3 (by simp)
  have s3 : [y1, y2, y3].Sublist (R0 ++ [y1, y2, y3]) := sublist_append_right ..
  have s2 : [y2, y3].Sublist (R0 ++ [y1, y2, y3]) := (sublist_cons_self ..).trans s3
  have sx : [x].Sublist (x :: (R0 ++ [y1, y2, y3])) := singleton_sublist.2 (mem_cons_self ..)
  have m2 : Nat.mul (2 ^ M) (2 ^ M) = 2 ^ (2 * M) := by
    show 2 ^ M * 2 ^ M = _; rw [← Nat.pow_add]; congr 1; omega
  have m3 : Nat.div (Nat.mul (2 ^ M) (Nat.mul (2 ^ M) (2 ^ M))) 4 = 2 ^ (3 * M - 2) := by
    rw [m2]; show 2 ^ M * 2 ^ (2 * M) / 2 ^ 2 = _
    rw [← Nat.pow_add, Nat.pow_div (by omega) (by omega)]; congr 1; omega
  have p2 : Nat.mul (2 ^ b) (2 ^ c) = 2 ^ (b + c) := (Nat.pow_add ..).symm
  have p3 : Nat.mul (2 ^ a) (2 ^ (b + c)) = 2 ^ (a + (b + c)) := (Nat.pow_add ..).symm
  have b2 : (both N1 A2 A3 (2 ^ x)).testBit (y2 + y3) = true := by
    rw [both_t, w.n1, w.a2, w.n2, w.a3, shr_t, shr_t, win_t _ _ _ (by omega), win_t _ _ _ (by omega),
      win_t _ _ _ (by omega),
      key hS e hT (s2.cons x) (nil_sublist _) (by simp only [wt_cons, wt_nil]; omega),
      key hS e hT (s2.cons x) sx (by simp only [wt_cons, wt_nil]; omega),
      key hS e hT (s2.cons_cons x) (nil_sublist _) (by simp only [wt_cons, wt_nil]; omega)]
    simp; omega
  have b3 : (both N2 A3 A4 (2 ^ x)).testBit (y1 + (y2 + y3)) = true := by
    rw [both_t, w.n2, w.a3, w.a4, shr_t, shr_t, win_t _ _ _ (by omega), win_t _ _ _ (by omega),
      win_t _ _ _ (by omega),
      key hS e hT (s3.cons x) (nil_sublist _) (by simp only [wt_cons, wt_nil]; omega),
      key hS e hT (s3.cons x) sx (by simp only [wt_cons, wt_nil]; omega),
      key hS e hT (s3.cons_cons x) (nil_sublist _) (by simp only [wt_cons, wt_nil]; omega)]
    simp; omega
  unfold t2 t3 at h
  rw [m3, m2, p2, p3] at h
  obtain ⟨u, hu⟩ := Nat.exists_eq_succ_of_ne_zero
    (range_ne_zero (lo := b + c) (hi := 2 * M) b2 (by omega) (by omega))
  obtain ⟨v, hv⟩ := Nat.exists_eq_succ_of_ne_zero
    (range_ne_zero (lo := a + (b + c)) (hi := 3 * M - 2) b3 (by omega) (by omega))
  rw [hu, hv] at h
  exact h

theorem l1_sound {k : Nat → Nat → Bool} {c : Nat} (hc : c ≠ 0) (h : l1 k c = true) :
    ∃ l M, (∀ i, c.testBit i = true → l ≤ i ∧ i ≤ M) ∧ k (2 ^ l) (2 ^ M) = true := by
  obtain ⟨m, rfl⟩ : ∃ m, c = m + 1 := ⟨c - 1, by omega⟩
  obtain ⟨l, h1, h2, h3, h4⟩ := low_bit (m+1) hc
  have h5 : force (clr (m+1)) (fun d => force (Nat.sub (m+1) d) fun e => last 91 (k e) (m+1) d) = true := h
  rw [force_eq, force_eq, show Nat.sub (m+1) (clr (m+1)) = 2 ^ l from h4] at h5
  obtain ⟨M, h6, h7⟩ := last_sound _ _ _ hc h5
  exact ⟨l, M, fun i hi => ⟨h2 i hi, h7 i hi⟩, h6⟩

theorem l3_sound (hS : Ctx k S) (hT : Snd T Pl) (w : Wins T N0 N1 N2 A2 A3 A4) {y1 y2 y3 c : Nat}
    {go : Bool} {R0 : List Nat} (e : S = Pl ++ x :: (R0 ++ [y1, y2, y3])) (hc : SubB [y1, y2, y3] c)
    (h : l3 go N1 N2 A2 A3 A4 (2 ^ x) c = true) : go = true := by
  have hs : [y1, y2, y3].Pairwise (· < ·) :=
    hS.inc.sublist (e ▸ ((sublist_append_right R0 _).cons x).trans (sublist_append_right Pl _))
  have h12 : y1 < y2 := (pairwise_cons.1 hs).1 y2 (by simp)
  have h23 : y2 < y3 := (pairwise_cons.1 (pairwise_cons.1 hs).2).1 y3 (by simp)
  obtain ⟨a, -, ha, -, h⟩ := pop_sound (ne_zero_of_bit (hc y1 (by simp))) h
  have hc2 := hc.clr_tail hs
  obtain ⟨b, -, hb, -, h⟩ := pop_sound (ne_zero_of_bit (hc2 y2 (by simp))) h
  have hc3 := hc2.clr_tail (pairwise_cons.1 hs).2
  have h3 := hc3 y3 (by simp)
  obtain ⟨l, M, hM, h⟩ := l1_sound (ne_zero_of_bit h3) h
  exact t2_sound hS hT w e h12 h23 (ha _ (hc _ (by simp))) (hb _ (hc2 _ (by simp))) (hM _ h3).1 (hM _ h3).2 h

theorem mask_ne {c : Nat} {R : List Nat} (hS : Ctx k S) (hR : R.Sublist S) (h1 : 0 < R.length) (h2 : R.length < k)
    (hc : SubB R c) : Nat.land c (msk R.length) ≠ 0 := by
  match R, h1 with
  | y :: R, _ =>
    have h3 := hS.th y R hR h2
    apply ne_zero_of_bit (i := y)
    have h4 : (msk (y :: R).length).testBit y = decide (y < 91 - g (y :: R).length) :=
      Nat.testBit_two_pow_sub_one ..
    rw [land_t, hc y (by simp), h4]; simp at h3 ⊢; omega

theorem child_sound (hS : Ctx k S) (e : S = Pl ++ x :: Rl) (hT : Snd T Pl) (w : Wins T N0 N1 N2 A2 A3 A4)
    (hk : Rl.length < k) {go : Nat → Nat → Bool} {c : Nat} (hc : SubB Rl c)
    (h : child Rl.length go N0 N1 N2 A2 A3 A4 (2 ^ x) c = true) :
    ∃ c', SubB Rl c' ∧ go (2 ^ x) c' = true := by
  have hr := row_sound hS e hT w hc
  refine ⟨_, hr, ?_⟩
  have hsub : Rl.Sublist S := e ▸ (sublist_cons_self x Rl).trans (sublist_append_right Pl _)
  match hq : Rl.length with
  | 0 => rw [hq] at h; have h : force _ _ = true := h; rwa [force_eq] at h
  | 1 => rw [hq] at h; have h : force _ _ = true := h; rwa [force_eq] at h
  | 2 => rw [hq] at h; have h : force _ _ = true := h; rwa [force_eq] at h
  | n+3 =>
    rw [hq] at h
    have h : force _ _ = true := h
    rw [force_eq] at h
    have hm := mask_ne hS hsub (by omega) hk hr
    rw [hq] at hm
    obtain ⟨u, hu⟩ := Nat.exists_eq_succ_of_ne_zero hm
    unfold c1 at h
    rw [hu] at h
    have h : walk n _ _ = true := h
    obtain ⟨h, h5⟩ := walk_sound n _ _ Rl (by omega) hr (hS.inc.sublist hsub) h
    have hd : (Rl.drop n).length = 3 := by rw [length_drop, hq]; omega
    match hR : Rl.drop n, hd with
    | [y1, y2, y3], _ =>
      rw [hR] at h5
      exact l3_sound (R0 := Rl.take n) hS hT w (by rw [← hR, take_append_drop]; exact e) h5 h

/-! ### The whole search -/

theorem loop_sound (hS : Ctx k S) (hT : Snd T Pl) (w : Wins T N0 N1 N2 A2 A3 A4) {q : Nat} {go : Nat → Nat → Bool}
    (hk : q + 1 < k) (e : S = Pl ++ Rl) (hq : Rl.length = q + 1) :
    ∀ (fuel c : Nat), SubB Rl c → loop (child q go N0 N1 N2 A2 A3 A4) (msk (q+1)) fuel c (Nat.repeat clr q c) = true →
      ∃ x R c', Rl = x :: R ∧ SubB R c' ∧ go (2 ^ x) c' = true
  | 0, _, _, h => by cases h
  | fuel+1, c, hc, h => by
    have hsub : Rl.Sublist S := e ▸ sublist_append_right Pl _
    have hinc := hS.inc.sublist hsub
    have h1 : SubB (Rl.drop q) (Nat.repeat clr q c) :=
      (walk_sound q (fun _ => true) c Rl (by omega) hc hinc (by
        have : ∀ n c, walk n (fun _ => true) c = true := by
          intro n; induction n with
          | zero => intro c; rfl
          | succ n ih => intro c; cases c with
            | zero => rfl
            | succ c => exact ih _
        exact this q c)).2
    have h2 : Nat.repeat clr q c ≠ 0 := by
      have hd : (Rl.drop q).length = 1 := by simp [hq]
      match hR : Rl.drop q, hd with
      | [y], _ => rw [hR] at h1; exact ne_zero_of_bit (h1 y (by simp))
    have hm := mask_ne hS hsub (by omega) (by omega) hc
    rw [hq] at hm
    obtain ⟨u, hu⟩ := Nat.exists_eq_succ_of_ne_zero hm
    obtain ⟨v, hv⟩ := Nat.exists_eq_succ_of_ne_zero h2
    unfold loop at h
    rw [hv] at h
    simp only [hu] at h
    have h : pop (lp (child q go N0 N1 N2 A2 A3 A4) (loop (child q go N0 N1 N2 A2 A3 A4) (msk (q+1)) fuel)
      (clr (v+1))) c = true := h
    obtain ⟨y, R, hyR⟩ : ∃ y R, Rl = y :: R := by
      match Rl, hq with
      | y :: R, _ => exact ⟨y, R, rfl⟩
    have hy := hc y (by simp [hyR])
    obtain ⟨l, -, h3, h4, h⟩ := pop_sound (ne_zero_of_bit hy) h
    unfold lp at h
    have h5 : child q go N0 N1 N2 A2 A3 A4 (2 ^ l) (clr c) = true ∧
        loop (child q go N0 N1 N2 A2 A3 A4) (msk (q+1)) fuel (clr c) (clr (v+1)) = true := by
      revert h
      cases child q go N0 N1 N2 A2 A3 A4 (2 ^ l) (clr c) with
      | false => intro h; cases h
      | true => intro h; exact ⟨rfl, h⟩
    by_cases hl : l = y
    · subst hl
      have hq' : R.length = q := by simpa [hyR] using hq
      obtain ⟨c', h6, h7⟩ := child_sound hS (hyR ▸ e) hT w (by omega) ((hyR ▸ hc : SubB (l :: R) c).clr_tail (hyR ▸ hinc))
        (by rw [hq']; exact h5.1)
      exact ⟨l, R, c', hyR, h6, h7⟩
    · refine loop_sound hS hT w hk e hq fuel (clr c) ?_ ?_
      · intro z hz
        have h6 := h3 y hy
        have hz' := hc z hz
        have h7 : z = y ∨ y < z := by
          rw [hyR] at hz hinc
          rcases mem_cons.1 hz with h | h
          · exact .inl h
          · exact .inr ((pairwise_cons.1 hinc).1 z h)
        rw [h4, hz']; simp; omega
      · rw [repeat_clr, hv]; exact h5.2

theorem node_sound (hS : Ctx k S) (tgt : Nat) : ∀ (q T c P : Nat) (Pl Rl : List Nat), S = Pl ++ Rl → Rl.length = q →
    q < k → Snd T Pl → SubB Rl c → (∀ i, P.testBit i = true ↔ i ∈ Pl) → node tgt q T c P = true →
    ∀ i, tgt.testBit i = true ↔ i ∈ S
  | 0, T, c, P, Pl, Rl, e, hq, _, _, _, hP, h => by
    have h : Nat.beq P tgt = true := h
    have h1 := Nat.eq_of_beq_eq_true h
    have h2 : Rl = [] := eq_nil_of_length_eq_zero hq
    subst h1 h2; simpa [e] using hP
  | q+1, T, c, P, Pl, Rl, e, hq, hk, hT, hc, hP, h => by
    have h : force T (fun T => force (others T) (n1 (node tgt q) q T c P)) = true := h
    rw [force_eq, force_eq] at h
    unfold n1 at h
    simp only [force_eq] at h
    have hinc := hS.inc.sublist (e ▸ sublist_append_right Pl Rl)
    have h := (walk_sound q _ _ Rl (by omega) hc hinc h).1
    have w : Wins T _ _ _ _ _ _ := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨x, R, c', rfl, h1, h2⟩ := loop_sound hS hT w hk e hq 91 c hc h
    have hx := (lt_of_mem hS e).1
    refine node_sound hS tgt q _ c' _ (Pl ++ [x]) R (by simp [e]) (by simpa using hq) (by omega)
      (snd_grow hx hT) h1 ?_ h2
    intro i
    rw [lor_t, Bool.or_eq_true, hP, Nat.testBit_two_pow, decide_eq_true_eq]
    simp [eq_comm]

theorem interval_bits (k s i : Nat) : ((2 ^ k - 1) * 2 ^ s).testBit i = true ↔ s ≤ i ∧ i < s + k := by
  rw [Nat.testBit_mul_two_pow, Nat.testBit_two_pow_sub_one, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  omega

theorem picks_sound (hS : Ctx k S) : ∀ (l R : List Nat) (K : Nat → Bool), S = l.reverse ++ R → picks l K = true →
    ∃ T, Snd T l.reverse ∧ K T = true
  | [], _, _, _, h => ⟨_, snd_nil, h⟩
  | i :: l, R, K, e, h => by
    have e' : S = l.reverse ++ i :: R := by simpa using e
    obtain ⟨T, hT, h⟩ := picks_sound hS l (i :: R) _ e' h
    have hi := (lt_of_mem hS e').1
    have h1 : (others T).testBit (14810 + i) = false :=
      key hS e' hT (U := [i]) (V := []) (singleton_sublist.2 (mem_cons_self ..)) (nil_sublist _)
        (by simp only [wt_cons, wt_nil]; omega)
    have h2 : Nat.land (Nat.shiftRight (others T) (Nat.add 14810 i)) 1 = 0 := by
      show (others T >>> (14810 + i)) &&& 1 = 0
      rw [Nat.testBit_eq_decide_div_mod_eq] at h1
      rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
      have := of_decide_eq_false h1; omega
    rw [h2] at h
    have h : force (grow T (2 ^ i)) K = true := h
    rw [force_eq] at h
    exact ⟨_, by rw [reverse_cons]; exact snd_grow hi hT, h⟩

/-- If the search from the largest elements `l` (latest first) succeeds, every admissible set that starts
with them is the target interval. -/
theorem start_sound (hS : Ctx k S) {l R : List Nat} (e : S = l.reverse ++ R) (hk : S.length = k)
    (h : start k l = true) : ∀ i, i ∈ S ↔ 90 - g k ≤ i ∧ i < 90 - g k + k := by
  obtain ⟨a, l, rfl⟩ : ∃ a l', l = a :: l' := by
    cases l with
    | nil => cases h
    | cons a l => exact ⟨a, l, rfl⟩
  have h : picks (a :: l) _ = true := h
  obtain ⟨T, hT, h⟩ := picks_sound hS _ R _ e h
  rw [force_eq] at h
  have hP : ∀ (l : List Nat) (i : Nat), (l.foldr (fun i P => Nat.lor P (2 ^ i)) 0).testBit i = true ↔ i ∈ l.reverse := by
    intro l i; induction l with
    | nil => simp
    | cons a l ih =>
      rw [foldr_cons, lor_t, Bool.or_eq_true, ih, Nat.testBit_two_pow, decide_eq_true_eq]; simp [or_comm, eq_comm]
  have hlen : (a :: l).length + R.length = k := by rw [← hk, e]; simp only [length_append, length_reverse]
  have hpos : 0 < (a :: l).length := by simp
  have := node_sound hS _ (k - (a :: l).length) _ _ _ (a :: l).reverse R e (by omega) (by omega) hT ?_ (hP _) h
  · intro i
    exact (this i).symm.trans (interval_bits k (90 - g k) i)
  · intro y hy
    have hy9 : y < 90 := hS.lt y (by simp [e, hy])
    have hay : a < y := by
      have := hS.inc; rw [e, pairwise_append] at this
      exact this.2.2 a (by simp) y hy
    have h1 : (2 ^ 90 - 2 ^ (a + 1)).testBit y = true := by
      have h2 : 2 ^ (a+1) - 1 < 2 ^ 90 :=
        Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos _) (by omega)) (Nat.pow_le_pow_right (by omega) (by omega))
      have h3 := Nat.testBit_two_pow_sub_succ h2 y
      rw [show 2 ^ (a+1) - 1 + 1 = 2 ^ (a+1) from Nat.sub_add_cancel (Nat.two_pow_pos _)] at h3
      rw [h3, Nat.testBit_two_pow_sub_one]; simp; omega
    show (Nat.land (2 ^ 90 - 2 ^ (a + 1)) _).testBit y = true
    rw [land_t, h1, shr_t, win_t _ _ _ (by omega),
      key hS e hT (singleton_sublist.2 hy) (nil_sublist _) (by simp only [wt_cons, wt_nil]; omega)]
    rfl

/-! ### All cases for one `k` -/

theorem g_mono {j k : Nat} (h : j ≤ k) : g j ≤ g k := by
  unfold g; exact Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))

theorem g_le (k : Nat) (h : k ≤ 18) : g k ≤ 90 := g_mono h

theorem arith {x a G : Nat} (hG : G ≤ 90) (h1 : x ≤ 90 - G) (h2 : a ≤ x) : x < a + (91 - G - a) := by omega

/-- Every admissible `k`-subset of `[1, g k]` that starts with the picks `l` is `[g k - k + 1, g k]`. -/
def Good (k : Nat) (l : List Nat) : Prop :=
  ∀ S, Ctx k S → S.length = k → (∀ x ∈ S, 90 - g k ≤ x) → ∀ R, S = l.reverse ++ R →
    ∀ i, i ∈ S ↔ 90 - g k ≤ i ∧ i < 90 - g k + k

def GoodL (k : Nat) (L : List (List Nat)) : Prop := ∀ l ∈ L, Good k l

theorem GoodL.of_all {k : Nat} {L : List (List Nat)} (h : L.all (start k) = true) : GoodL k L :=
  fun l hl _ hS hk _ _ e => start_sound hS e hk (all_eq_true.1 h l hl)

theorem GoodL.append {k : Nat} {L M : List (List Nat)} (h1 : GoodL k L) (h2 : GoodL k M) : GoodL k (L ++ M) :=
  fun l hl => (mem_append.1 hl).elim (h1 l) (h2 l)

theorem good_of_exts {k : Nat} (h2 : 2 ≤ k) {l : List Nat} (hl : l.length < k) (h : GoodL k (exts k l)) : Good k l := by
  intro S hS hk h0 R e
  match R with
  | [] => rw [e] at hk; simp at hk; omega
  | x :: R =>
    have hx : x ∈ S := by simp [e]
    have hlo : lo k l ≤ x := by
      cases l with
      | nil => exact h0 x hx
      | cons a l =>
        have := hS.inc; rw [e, pairwise_append] at this
        exact this.2.2 a (by simp) x (mem_cons_self ..)
    have hub : x ≤ 90 - g (k - max l.length 1) := by
      have hlen : l.length + (R.length + 1) = k := by rw [← hk, e]; simp
      by_cases h1 : 1 ≤ l.length
      · have h3 := hS.th x R (e ▸ sublist_append_right ..) (by simp; omega)
        rw [Nat.max_eq_left h1, show k - l.length = (x :: R).length by simp; omega]; omega
      · have h4 : l = [] := eq_nil_of_length_eq_zero (by omega)
        subst h4
        match R, hlen with
        | [], hlen => simp at hlen; omega
        | y :: R, hlen =>
          have h3 := hS.th y R (e ▸ sublist_cons_self ..) (by simp at hlen ⊢; omega)
          have h5 := hS.inc; rw [e] at h5
          have h6 := (pairwise_cons.1 h5).1 y (by simp)
          simp only [length_nil, Nat.zero_max]
          rw [show k - 1 = (y :: R).length by simp at hlen ⊢; omega]; omega
    refine h (x :: l) ?_ S hS hk h0 R (by simp [e])
    simp only [exts, mem_map, mem_range'_1]
    exact ⟨x, ⟨hlo, arith (g_le _ (by have := hS.len; omega)) hub hlo⟩, rfl⟩

theorem eat_sound {k : Nat} (h2 : 2 ≤ k) : ∀ (d : Nat) (l : List Nat) (rest rest' : List (List Nat)), l.length + d ≤ k →
    eat k d l rest = some rest' → GoodL k rest → Good k l ∧ GoodL k rest'
  | 0, _, _, _, _, h, _ => by cases h
  | d+1, l, [], _, _, h, _ => by cases h
  | d+1, l, r :: rs, rest', hd, h, hg => by
    unfold eat at h
    by_cases hr : r = l
    · simp only [hr, ite_true, Option.some.injEq] at h
      subst h; subst hr
      exact ⟨hg _ (by simp), fun l hl => hg l (by simp [hl])⟩
    · simp only [hr, ite_false] at h
      have fold : ∀ (L : List (List Nat)) (o : Option (List (List Nat))), (∀ l' ∈ L, l'.length = l.length + 1) →
          (∀ r, o = some r → GoodL k r) → L.foldl (fun o l' => o.bind (eat k d l')) o = some rest' →
          GoodL k L ∧ GoodL k rest' := by
        intro L
        induction L with
        | nil => intro o _ ho h; exact ⟨fun _ h => by simp at h, ho _ h⟩
        | cons a L ih =>
          intro o hL ho h
          rw [foldl_cons] at h
          cases o with
          | none =>
            have : ∀ L : List (List Nat), L.foldl (fun o l' => o.bind (eat k d l')) none = none := by
              intro L; induction L with
              | nil => rfl
              | cons a L ih => simpa using ih
            simp [this] at h
          | some r =>
            have hstep : ∀ r', eat k d a r = some r' → Good k a ∧ GoodL k r' := fun r' h' =>
              eat_sound h2 d a r r' (by have := hL a (by simp); omega) h' (ho r rfl)
            have h3 := ih _ (fun l' h' => hL l' (by simp [h'])) (fun r' h' => (hstep r' h').2) h
            refine ⟨fun l' hl' => ?_, h3.2⟩
            rcases mem_cons.1 hl' with rfl | hl'
            · cases he : eat k d l' r with
              | none =>
                have : ∀ L : List (List Nat), L.foldl (fun o l' => o.bind (eat k d l')) none = none := by
                  intro L; induction L with
                  | nil => rfl
                  | cons a L ih => simpa using ih
                have h4 : L.foldl (fun o l' => o.bind (eat k d l')) (eat k d l' r) = some rest' := h
                rw [he, this] at h4; cases h4
              | some r' => exact (hstep r' he).1
            · exact h3.1 l' hl'
      have := fold (exts k l) _ (by simp only [exts, mem_map]; rintro _ ⟨i, _, rfl⟩; simp)
        (fun r h' => by cases h'; exact hg) h
      exact ⟨good_of_exts h2 (by omega) this.1, this.2⟩

/-- What the kernel has to establish for `k`. -/
def SearchOK (k : Nat) : Prop := Good k []

theorem SearchOK.of_cover {k d : Nat} {L : List (List Nat)} (h2 : 2 ≤ k) (hd : d ≤ k) (h : GoodL k L)
    (hc : eat k d [] L = some []) : SearchOK k :=
  (eat_sound h2 d [] L [] (by simpa using hd) hc h).1

end Erdos875
