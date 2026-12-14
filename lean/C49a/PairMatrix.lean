module

public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.List.Basic

/-!
# Pair matrices over a finite list

For a list `ws` of length at most `P`, a set of ordered pairs of positions is stored in one
natural number: the pair `(i, j)` is bit `i * P + j`. For a Boolean attribute `b` of the
entries, `eqM` holds the pairs on which `b` agrees and `nandM` the pairs on which `b` is not
true twice. For a fixed mask `y`, the conjunction `tAnd` of one such matrix per bit of `y`
contains every pair `(i, j)` for which `y`, `ws[i]`, `ws[j]` have equal pairwise intersections.
A whole row of pairs is handled by one bitwise operation on a large number, which keeps
kernel evaluation short.

The functions are written with recursors and the primitive operations `Nat.land`, `Nat.lor`,
`Nat.shiftLeft`, `Nat.shiftRight`, `Nat.beq`, which the kernel evaluates directly. The list
is supplied in chunks so that intermediate values stay small.
-/

@[expose] public section

namespace C49aSunflower.PairMatrix

/-! ### Kernel-friendly primitives -/

/-- Bit `k` of `x`, by primitive operations. -/
def bitB (x k : Nat) : Bool := Nat.beq (Nat.land (Nat.shiftRight x k) 1) 1

theorem bitB_eq_testBit (x k : Nat) : bitB x k = x.testBit k := by
  unfold bitB
  rw [Nat.testBit_eq_decide_div_mod_eq]
  change Nat.beq ((x >>> k) &&& 1) 1 = _
  rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
  by_cases h : x / 2 ^ k % 2 = 1
  · rw [h]; simp
  · have h0 : x / 2 ^ k % 2 = 0 := by omega
    rw [h0]; rfl

/-- Length of a list. -/
noncomputable def lenF {α : Type} (ws : List α) : Nat :=
  @List.rec α (fun _ => Nat) 0 (fun _ _ ih => Nat.succ ih) ws

theorem lenF_eq {α : Type} (ws : List α) : lenF ws = ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih => change Nat.succ (lenF ws) = _; rw [ih]; rfl

/-- Concatenation of a list of chunks. -/
noncomputable def flatF {α : Type} (wss : List (List α)) : List α :=
  @List.rec (List α) (fun _ => List α) []
    (fun ch _ ih => @List.rec α (fun _ => List α) ih (fun w _ ih2 => w :: ih2) ch) wss

private theorem appF_eq {α : Type} (ch tl : List α) :
    @List.rec α (fun _ => List α) tl (fun w _ ih2 => w :: ih2) ch = ch ++ tl := by
  induction ch with
  | nil => rfl
  | cons w ch ih =>
    change w :: @List.rec α (fun _ => List α) tl (fun w _ ih2 => w :: ih2) ch = _
    rw [ih]; rfl

theorem flatF_nil {α : Type} : flatF ([] : List (List α)) = [] := rfl

theorem flatF_cons {α : Type} (ch : List α) (wss : List (List α)) :
    flatF (ch :: wss) = ch ++ flatF wss := by
  change @List.rec α (fun _ => List α) (flatF wss) (fun w _ ih2 => w :: ih2) ch = _
  exact appF_eq ch (flatF wss)

theorem flatF_singleton {α : Type} (ws : List α) : flatF [ws] = ws := by
  rw [flatF_cons, flatF_nil, List.append_nil]

/-- All entries of a list satisfy `p`. -/
noncomputable def allF {α : Type} (p : α → Bool) (ws : List α) : Bool :=
  @List.rec α (fun _ => Bool) true (fun w _ ih => p w && ih) ws

theorem allF_spec {α : Type} {p : α → Bool} {ws : List α} (h : allF p ws = true) :
    ∀ w ∈ ws, p w = true := by
  induction ws with
  | nil => intro w hw; cases hw
  | cons a ws ih =>
    have h' : (p a && allF p ws) = true := h
    rw [Bool.and_eq_true] at h'
    intro w hw
    cases hw with
    | head => exact h'.1
    | tail _ hw => exact ih h'.2 w hw

/-- Number of entries of a list that satisfy `p`. -/
noncomputable def countF {α : Type} (p : α → Bool) (ws : List α) : Nat :=
  @List.rec α (fun _ => Nat) 0 (fun w _ ih => cond (p w) (Nat.succ ih) ih) ws

theorem countF_eq {α : Type} (p : α → Bool) (ws : List α) :
    countF p ws = (ws.filter p).length := by
  induction ws with
  | nil => rfl
  | cons a ws ih =>
    change cond (p a) (Nat.succ (countF p ws)) (countF p ws) = _
    rw [ih]
    cases h : p a <;> simp [h]

/-! ### Rows -/

/-- The number whose `i`-th block of `P` bits is `g ws[i]`. -/
noncomputable def rowsF {α : Type} (P : Nat) (g : α → Nat) (ws : List α) : Nat :=
  @List.rec α (fun _ => Nat) 0 (fun w _ ih => Nat.lor (g w) (Nat.shiftLeft ih P)) ws

theorem rowsF_nil {α : Type} (P : Nat) (g : α → Nat) : rowsF P g [] = 0 := rfl

theorem rowsF_cons {α : Type} (P : Nat) (g : α → Nat) (w : α) (ws : List α) :
    rowsF P g (w :: ws) = g w ||| (rowsF P g ws <<< P) := rfl

/-- The same as `rowsF`, for a list given in chunks. -/
noncomputable def rowsFC {α : Type} (P : Nat) (g : α → Nat) (wss : List (List α)) : Nat :=
  @List.rec (List α) (fun _ => Nat) 0
    (fun ch _ ih => Nat.lor (rowsF P g ch) (Nat.shiftLeft ih (Nat.mul P (lenF ch)))) wss

theorem rowsFC_nil {α : Type} (P : Nat) (g : α → Nat) : rowsFC P g [] = 0 := rfl

theorem rowsFC_cons {α : Type} (P : Nat) (g : α → Nat) (ch : List α) (wss : List (List α)) :
    rowsFC P g (ch :: wss) = rowsF P g ch ||| (rowsFC P g wss <<< (P * lenF ch)) := rfl

theorem rowsF_append {α : Type} (P : Nat) (g : α → Nat) (a b : List α) :
    rowsF P g (a ++ b) = rowsF P g a ||| (rowsF P g b <<< (P * a.length)) := by
  induction a with
  | nil => simp [rowsF_nil]
  | cons w a ih =>
    rw [List.cons_append, rowsF_cons, ih, rowsF_cons, Nat.shiftLeft_or_distrib,
      ← Nat.shiftLeft_add, List.length_cons, Nat.mul_succ, Nat.lor_assoc]

theorem rowsFC_eq {α : Type} (P : Nat) (g : α → Nat) (wss : List (List α)) :
    rowsFC P g wss = rowsF P g (flatF wss) := by
  induction wss with
  | nil => rfl
  | cons ch wss ih => rw [rowsFC_cons, flatF_cons, rowsF_append, ih, lenF_eq]

theorem rowsF_lt {α : Type} (P : Nat) (g : α → Nat) (ws : List α)
    (hlt : ∀ w ∈ ws, g w < 2 ^ P) : rowsF P g ws < 2 ^ (P * ws.length) := by
  induction ws with
  | nil => simp [rowsF_nil]
  | cons a ws ih =>
    rw [rowsF_cons, List.length_cons, Nat.mul_succ]
    have h1 : g a < 2 ^ (P * ws.length + P) :=
      lt_of_lt_of_le (hlt a List.mem_cons_self) (Nat.pow_le_pow_right (by decide) (by omega))
    have h2 : rowsF P g ws <<< P < 2 ^ (P * ws.length + P) := by
      rw [Nat.shiftLeft_eq, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right
        (ih (fun w hw => hlt w (List.mem_cons_of_mem _ hw))) (Nat.two_pow_pos P)
    exact Nat.or_lt_two_pow h1 h2

theorem rowsF_testBit {α : Type} (P : Nat) (g : α → Nat) :
    ∀ (ws : List α), (∀ w ∈ ws, g w < 2 ^ P) → ∀ (i j : Nat) (w : α), ws[i]? = some w →
      j < P → (rowsF P g ws).testBit (i * P + j) = (g w).testBit j := by
  intro ws
  induction ws with
  | nil => intro _ i j w h; simp at h
  | cons a ws ih =>
    intro hlt i j w h hj
    rw [rowsF_cons, Nat.testBit_or, Nat.testBit_shiftLeft]
    cases i with
    | zero =>
      have ha : a = w := by simpa using h
      subst ha
      have hnot : ¬ P ≤ j := by omega
      simp [hnot]
    | succ i =>
      have h' : ws[i]? = some w := by simpa using h
      have hge : P ≤ (i + 1) * P + j := by rw [Nat.succ_mul]; omega
      have ha : (g a).testBit ((i + 1) * P + j) = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (hlt a List.mem_cons_self)
          (Nat.pow_le_pow_right (by decide) hge))
      have hsub : (i + 1) * P + j - P = i * P + j := by rw [Nat.succ_mul]; omega
      rw [ha, hsub, ih (fun w hw => hlt w (List.mem_cons_of_mem _ hw)) i j w h' hj]
      simp [hge]

theorem rowsFC_testBit {α : Type} {P : Nat} {g : α → Nat} {wss : List (List α)}
    (hlt : ∀ w ∈ flatF wss, g w < 2 ^ P) {i j : Nat} {w : α}
    (hi : (flatF wss)[i]? = some w) (hj : j < P) :
    (rowsFC P g wss).testBit (i * P + j) = (g w).testBit j := by
  rw [rowsFC_eq]
  exact rowsF_testBit P g (flatF wss) hlt i j w hi hj

/-! ### Columns and pair matrices -/

/-- Bit `j` says whether `b` holds for entry `j`. -/
noncomputable def colB {α : Type} (b : α → Bool) (wss : List (List α)) : Nat :=
  rowsFC 1 (fun w => cond (b w) 1 0) wss

theorem colB_testBit {α : Type} {b : α → Bool} {wss : List (List α)} {j : Nat} {w : α}
    (hj : (flatF wss)[j]? = some w) : (colB b wss).testBit j = b w := by
  have h := rowsFC_testBit (P := 1) (g := fun w => cond (b w) 1 0) (wss := wss)
    (fun w _ => by cases b w <;> decide) hj (Nat.lt_succ_self 0)
  rw [Nat.mul_one, Nat.add_zero] at h
  unfold colB
  rw [h]
  cases b w <;> rfl

theorem colB_lt {α : Type} (b : α → Bool) (wss : List (List α)) {P : Nat}
    (hP : (flatF wss).length ≤ P) : colB b wss < 2 ^ P := by
  unfold colB
  rw [rowsFC_eq]
  have h := rowsF_lt 1 (fun w => cond (b w) 1 0) (flatF wss) (fun w _ => by cases b w <;> decide)
  rw [Nat.one_mul] at h
  exact lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) hP)

/-- Pairs `(i, j)` on which `b` takes the same value. -/
noncomputable def eqM {α : Type} (P : Nat) (b : α → Bool) (wss : List (List α)) : Nat :=
  rowsFC P (fun w => cond (b w) (colB b wss) (colB (fun w => !b w) wss)) wss

/-- Pairs `(i, j)` on which `b` is not true twice. -/
noncomputable def nandM {α : Type} (P : Nat) (b : α → Bool) (wss : List (List α)) : Nat :=
  rowsFC P (fun w => cond (b w) (colB (fun w => !b w) wss) (colB (fun _ => true) wss)) wss

theorem lt_of_getElem?_eq_some {α : Type} {ws : List α} {j : Nat} {w : α} {P : Nat}
    (hP : ws.length ≤ P) (hj : ws[j]? = some w) : j < P := by
  have := (List.getElem?_eq_some_iff.mp hj).1
  omega

theorem eqM_testBit {α : Type} {P : Nat} {b : α → Bool} {wss : List (List α)}
    (hP : (flatF wss).length ≤ P) {i j : Nat} {a c : α}
    (hi : (flatF wss)[i]? = some a) (hj : (flatF wss)[j]? = some c) :
    (eqM P b wss).testBit (i * P + j) = (b a == b c) := by
  unfold eqM
  rw [rowsFC_testBit (fun w _ => by cases b w <;> exact colB_lt _ wss hP) hi
    (lt_of_getElem?_eq_some hP hj)]
  cases ha : b a
  · rw [Bool.cond_false, colB_testBit hj]; cases b c <;> rfl
  · rw [Bool.cond_true, colB_testBit hj]; cases b c <;> rfl

theorem nandM_testBit {α : Type} {P : Nat} {b : α → Bool} {wss : List (List α)}
    (hP : (flatF wss).length ≤ P) {i j : Nat} {a c : α}
    (hi : (flatF wss)[i]? = some a) (hj : (flatF wss)[j]? = some c) :
    (nandM P b wss).testBit (i * P + j) = !(b a && b c) := by
  unfold nandM
  rw [rowsFC_testBit (fun w _ => by cases b w <;> exact colB_lt _ wss hP) hi
    (lt_of_getElem?_eq_some hP hj)]
  cases ha : b a
  · rw [Bool.cond_false, colB_testBit hj]; rfl
  · rw [Bool.cond_true, colB_testBit hj]; cases b c <;> rfl

/-! ### Conjunction over the bits of a mask -/

/-- `acc &&& sel (nb-1) y_(nb-1) &&& ... &&& sel 0 y_0`. -/
noncomputable def andSel (sel : Nat → Bool → Nat) (y : Nat) (nb : Nat) (acc : Nat) : Nat :=
  @Nat.rec (fun _ => Nat → Nat) (fun acc => acc)
    (fun k ih acc => ih (Nat.land acc (sel k (bitB y k)))) nb acc

theorem andSel_zero (sel : Nat → Bool → Nat) (y acc : Nat) : andSel sel y 0 acc = acc := rfl

theorem andSel_succ (sel : Nat → Bool → Nat) (y k acc : Nat) :
    andSel sel y (k + 1) acc = andSel sel y k (acc &&& sel k (bitB y k)) := rfl

theorem andSel_testBit {sel : Nat → Bool → Nat} {y n : Nat} :
    ∀ (nb acc : Nat), (∀ k < nb, (sel k (y.testBit k)).testBit n = true) →
      acc.testBit n = true → (andSel sel y nb acc).testBit n = true := by
  intro nb
  induction nb with
  | zero => intro acc _ hacc; exact hacc
  | succ k ih =>
    intro acc h hacc
    rw [andSel_succ]
    apply ih _ (fun k' hk' => h k' (Nat.lt_succ_of_lt hk'))
    rw [Nat.testBit_and, hacc, bitB_eq_testBit, h k (Nat.lt_succ_self k)]
    rfl

/-- All of the low `n` bits. -/
def fullM (n : Nat) : Nat := Nat.sub (Nat.shiftLeft 1 n) 1

theorem fullM_testBit {n m : Nat} (h : m < n) : (fullM n).testBit m = true := by
  change ((1 <<< n) - 1).testBit m = true
  rw [Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one]
  exact decide_eq_true h

/-- The matrix selected by one bit of the fixed mask. -/
noncomputable def pairSel {α : Type} (P : Nat) (accs : Nat → α → Bool) (wss : List (List α))
    (k : Nat) (x : Bool) : Nat :=
  cond x (eqM P (accs k) wss) (nandM P (accs k) wss)

/-- Pairs `(i, j)` such that the mask `y` and the entries `i`, `j` have equal pairwise
intersections on the `nb` coordinates read by `accs`. -/
noncomputable def tAnd {α : Type} (P : Nat) (accs : Nat → α → Bool) (wss : List (List α))
    (y nb : Nat) : Nat :=
  andSel (pairSel P accs wss) y nb (fullM (Nat.mul P P))

theorem tAnd_testBit {α : Type} {P : Nat} {accs : Nat → α → Bool} {wss : List (List α)}
    (hP : (flatF wss).length ≤ P) {i j : Nat} {a c : α}
    (hi : (flatF wss)[i]? = some a) (hj : (flatF wss)[j]? = some c) {y nb : Nat}
    (h : ∀ k < nb, (y.testBit k && accs k a) = (y.testBit k && accs k c) ∧
      (y.testBit k && accs k a) = (accs k a && accs k c)) :
    (tAnd P accs wss y nb).testBit (i * P + j) = true := by
  have hiP : i < P := lt_of_getElem?_eq_some hP hi
  have hjP : j < P := lt_of_getElem?_eq_some hP hj
  unfold tAnd
  apply andSel_testBit
  · intro k hk
    obtain ⟨h1, h2⟩ := h k hk
    unfold pairSel
    cases hy : y.testBit k
    · rw [Bool.cond_false, nandM_testBit hP hi hj]
      rw [hy] at h2
      cases ha : accs k a <;> cases hc : accs k c <;> simp_all
    · rw [Bool.cond_true, eqM_testBit hP hi hj]
      rw [hy] at h1
      cases ha : accs k a <;> cases hc : accs k c <;> simp_all
  · apply fullM_testBit
    change i * P + j < P * P
    calc i * P + j < i * P + P := by omega
      _ = (i + 1) * P := by rw [Nat.succ_mul]
      _ ≤ P * P := Nat.mul_le_mul_right P hiP

/-! ### Positions -/

theorem pair_idx_inj {P i j i' j' : Nat} (hj : j < P) (hj' : j' < P)
    (h : i * P + j = i' * P + j') : i = i' ∧ j = j' := by
  have hP : 0 < P := by omega
  have e1 : (i * P + j) / P = i := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hP, Nat.div_eq_of_lt hj, Nat.zero_add]
  have e2 : (i' * P + j') / P = i' := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hP, Nat.div_eq_of_lt hj', Nat.zero_add]
  have hii : i = i' := by rw [← e1, ← e2, h]
  subst hii
  exact ⟨rfl, by omega⟩

theorem one_shiftLeft_testBit {n m : Nat} (h : (Nat.shiftLeft 1 n).testBit m = true) : m = n := by
  change (1 <<< n).testBit m = true at h
  rw [Nat.one_shiftLeft, Nat.testBit_two_pow] at h
  exact (of_decide_eq_true h).symm

end C49aSunflower.PairMatrix
