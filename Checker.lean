import Challenge
/-
The search program evaluated by the Lean kernel. It uses only `Nat` operations and recursors, so that
kernel reduction is fast. `Soundness.lean` proves that a `true` answer means what it should.

Index `i` stands for the element `90 - i`, so listing elements in decreasing order means listing
indices in increasing order. A pick `i` is passed around as `p = 2^i`.
-/
namespace Erdos875
noncomputable section

/-- `k n`, but the kernel evaluates `n` first. -/
def force (n : Nat) (k : Nat → Bool) : Bool := Nat.rec (k 0) (fun m _ => k (Nat.succ m)) n

/-- `T` codes signed subset sums `∑C - ∑B` of the elements picked so far, together with `|C| - |B|`:
bit `16900 + ∑_C (2000 + x) - ∑_B (2000 + x)`. This adds the element `90 - i`. -/
def grow (T p : Nat) : Nat :=
  Nat.mod (Nat.lor (Nat.lor T (Nat.div (Nat.shiftLeft T 2090) p)) (Nat.shiftRight (Nat.mul T p) 2090)) (Nat.pow 2 34000)
def dn (s T : Nat) : Nat := Nat.lor T (Nat.shiftRight T s)
def up (s T : Nat) : Nat := Nat.lor T (Nat.shiftLeft T s)
/-- Bits of `T` moved by nonzero multiples of 2000: sums realised with a wrong cardinality. -/
def others (T : Nat) : Nat :=
  Nat.lor (dn 16000 (dn 8000 (dn 4000 (dn 2000 (Nat.shiftRight T 2000)))))
          (up 8000 (up 4000 (up 2000 (Nat.shiftLeft T 2000))))
/-- Complement of the 450 bits of `F` from bit `s` on. -/
def win (F s : Nat) : Nat := Nat.sub (Nat.pow 2 450) (Nat.succ (Nat.mod (Nat.shiftRight F s) (Nat.pow 2 450)))
def both (N A B p : Nat) : Nat := Nat.land (Nat.land A (Nat.shiftRight (Nat.mul N p) 90)) (Nat.div B p)

/-- Remove the `n` lowest set bits; `true` if there are fewer than `n`. -/
def walk (n : Nat) : (Nat → Bool) → Nat → Bool :=
  Nat.rec (fun k c => k c) (fun _ ih k c => Nat.rec true (fun m _ => ih k (Nat.land (Nat.succ m) m)) c) n
/-- `k (lowest set bit) (other bits)`; `true` for `c = 0`. -/
def pop (k : Nat → Nat → Bool) (c : Nat) : Bool :=
  Nat.rec true (fun m _ => force (Nat.land (Nat.succ m) m) fun d => force (Nat.sub (Nat.succ m) d) fun p => k p d) c
/-- `k (highest set bit of p)`, where `c` is `p` without its lowest set bit. -/
def last (fuel : Nat) (k : Nat → Bool) : Nat → Nat → Bool :=
  Nat.rec (fun _ _ => false) (fun _ ih p c => Nat.rec (k p) (fun m _ => ih (Nat.succ m) (Nat.land (Nat.succ m) m)) c) fuel

/-- Is some sum of three remaining elements still possible? -/
def t3 (go : Bool) (N2 A3 A4 p a b e M : Nat) : Bool :=
  Nat.rec true (fun _ _ => go) (Nat.div (Nat.mod (both N2 A3 A4 p) (Nat.div (Nat.mul M (Nat.mul M M)) 4)) (Nat.mul a (Nat.mul b e)))
/-- Is some sum of two remaining elements still possible? -/
def t2 (go : Bool) (N1 N2 A2 A3 A4 p a b e M : Nat) : Bool :=
  Nat.rec true (fun _ _ => t3 go N2 A3 A4 p a b e M) (Nat.div (Nat.mod (both N1 A2 A3 p) (Nat.mul M M)) (Nat.mul b e))
def l1 (k : Nat → Nat → Bool) (c : Nat) : Bool :=
  Nat.rec true (fun m _ => force (Nat.land (Nat.succ m) m) fun d => force (Nat.sub (Nat.succ m) d) fun e => last 91 (k e) (Nat.succ m) d) c
def l3 (go : Bool) (N1 N2 A2 A3 A4 p c : Nat) : Bool :=
  pop (fun a c => pop (fun b c => l1 (t2 go N1 N2 A2 A3 A4 p a b) c) c) c
/-- Indices at most `90 - g q`. -/
def msk (q : Nat) : Nat := Nat.pred (Nat.pow 2 (Nat.sub 91 (g q)))
def c1 (go : Nat → Nat → Bool) (gm n N1 N2 A2 A3 A4 p c : Nat) : Bool :=
  Nat.rec true (fun _ _ => walk n (l3 (go p c) N1 N2 A2 A3 A4 p) c) (Nat.land c gm)
def c0 (k : Nat → Nat → Bool) (N0 A2 p c : Nat) : Bool := force (both N0 c A2 p) (k p)
/-- Treat the pick `p`, after which `q` more elements are needed. -/
def child (q : Nat) (go : Nat → Nat → Bool) (N0 N1 N2 A2 A3 A4 : Nat) : Nat → Nat → Bool :=
   Nat.rec (c0 go N0 A2) (fun q1 _ => Nat.rec (c0 go N0 A2) (fun q2 _ => Nat.rec (c0 go N0 A2)
     (fun n _ => c0 (c1 go (msk (n+3)) n N1 N2 A2 A3 A4) N0 A2) q2) q1) q
def lp (f : Nat → Nat → Bool) (ih : Nat → Nat → Bool) (h p d : Nat) : Bool := Bool.rec false (ih d h) (f p d)
/-- Try the candidates in `c` in turn. `h` is `c` without its `q` lowest bits. -/
def loop (f : Nat → Nat → Bool) (gm : Nat) (fuel : Nat) : Nat → Nat → Bool :=
  Nat.rec (fun _ _ => false) (fun _ ih c h => Nat.rec true (fun h1 _ =>
    Nat.rec true (fun _ _ => pop (lp f ih (Nat.land (Nat.succ h1) h1)) c) (Nat.land c gm)) h) fuel
def n1 (ih : Nat → Nat → Nat → Bool) (q T c P F : Nat) : Bool :=
  force (win F 16810) fun N0 => force (win F 14720) fun N1 => force (win F 12630) fun N2 =>
  force (Nat.shiftRight N2 90) fun A2 => force (Nat.shiftRight (win F 10540) 90) fun A3 =>
  force (Nat.shiftRight (win F 8450) 90) fun A4 =>
  walk q (loop (child q (fun p c => ih (grow T p) c (Nat.lor P p)) N0 N1 N2 A2 A3 A4) (msk (q+1)) 91 c) c
/-- `q` more elements are needed, from the candidates `c`; `P` is the set of indices picked so far.
The answer is `true` if the only completion found is `tgt`. -/
def node (tgt : Nat) (q : Nat) : Nat → Nat → Nat → Bool :=
  Nat.rec (fun _ _ P => Nat.beq P tgt) (fun q ih T c P => force T fun T => force (others T) (n1 ih q T c P)) q

/-- Pick the indices in `l` (last entry first) and pass on `T`; `true` if `l` is not admissible. -/
def picks (l : List Nat) : (Nat → Bool) → Bool :=
  List.rec (fun k => k (2 ^ 16900)) (fun i _ ih k => ih fun T =>
    Bool.rec true (force (grow T (2 ^ i)) k) (Nat.beq (Nat.land (Nat.shiftRight (others T) (Nat.add 14810 i)) 1) 0)) l

/-- Search all admissible `k`-sets whose largest elements have the indices in `l` (latest pick first).
`true` means that there is none, except possibly `[g k - k + 1, g k]`. -/
def start (k : Nat) : List Nat → Bool
  | [] => false
  | a :: l => picks (a :: l) fun T =>
      force (Nat.land (2 ^ 90 - 2 ^ (a + 1)) (Nat.shiftRight (win (others T) 14720) 90)) fun c =>
      node ((2 ^ k - 1) * 2 ^ (90 - g k)) (k - (a :: l).length) T c ((a :: l).foldr (fun i P => Nat.lor P (2 ^ i)) 0)

/-- Smallest index that may follow the picks `l`. -/
def lo (k : Nat) : List Nat → Nat
  | [] => 90 - g k
  | a :: _ => a + 1

/-- The possible continuations of `l` by one pick, for admissible `k`-subsets of `[1, g k]`. -/
def exts (k : Nat) (l : List Nat) : List (List Nat) :=
  (List.range' (lo k l) (91 - g (k - max l.length 1) - lo k l)).map (· :: l)

/-- Check that the lists in `rest` cover all continuations of `l`, in depth-first order.
Returns the unused part of `rest`. -/
def eat (k : Nat) : Nat → List Nat → List (List Nat) → Option (List (List Nat))
  | 0, _, _ => none
  | d+1, l, rest =>
    match rest with
    | [] => none
    | r :: rs => if r = l then some rs else (exts k l).foldl (fun o l' => o.bind (eat k d l')) (some rest)
end
end Erdos875
