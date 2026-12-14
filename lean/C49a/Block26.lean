module

public import C49a.Gluing
public import C49a.CoreMasks
public import C49a.Certificates

/-!
# The 26-point block

A set consists of a six-point core and two ten-point pendants.
`mainFamily` is the pure gluing part of G. Du's block: the host family `X` with a copy of
the pendant family `H` attached at each of its two pendant points (104,866 sets).
`extraFamily` consists of the sets listed in `C49a.Extras`.

The pure gluing part is strongly sunflower-free by the gluing argument, as in Du's proof.
A triple that contains an extra set is excluded by the certificates of
`C49a.Certificates`. The proofs below do not depend on the particular list of extra sets.
-/

@[expose] public section

namespace C49aSunflower.Block26

open C49aSunflower.Gluing C49aSunflower.CoreMasks C49aSunflower.PairMatrix
open C49aSunflower.Certificates C49aSunflower.Extras

/-! ### Bitmask-to-`Finset` Bridge -/

/-- Convert a natural-number bitmask `m` to a subset of `Fin n`. -/
def natToFinset (n : ℕ) (m : Nat) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n => m.testBit i.val)

@[simp]
theorem mem_natToFinset {n : ℕ} {m : Nat} {i : Fin n} :
    i ∈ natToFinset n m ↔ m.testBit i.val = true := by
  simp [natToFinset]

theorem natToFinset_inter (n : ℕ) (a b : Nat) :
    natToFinset n (a &&& b) = natToFinset n a ∩ natToFinset n b := by
  ext i
  simp [Nat.testBit_and]

theorem natToFinset_inj {n : ℕ} {a b : Nat} (ha : a < 2 ^ n) (hb : b < 2 ^ n)
    (heq : natToFinset n a = natToFinset n b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < n
  · have hmem := Finset.ext_iff.mp heq ⟨k, hk⟩
    simp only [mem_natToFinset] at hmem
    cases h1 : a.testBit k <;> cases h2 : b.testBit k <;> simp_all
  · have hge : n ≤ k := Nat.le_of_not_lt hk
    have hpow : 2 ^ n ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hge
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ha hpow),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hb hpow)]

theorem natToFinset_subset_iff {n : ℕ} {a b : Nat} (ha : a < 2 ^ n) :
    natToFinset n a ⊆ natToFinset n b ↔ subMask a b = true := by
  rw [subMask_eq_true_iff]
  constructor
  · intro hsub k hta
    by_cases hk : k < n
    · exact mem_natToFinset.mp (hsub (mem_natToFinset.mpr hta : (⟨k, hk⟩ : Fin n) ∈ _))
    · have hge : n ≤ k := Nat.le_of_not_lt hk
      have hpow : 2 ^ n ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hge
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ha hpow)] at hta
      exact Bool.noConfusion hta
  · intro h i hi
    exact mem_natToFinset.mpr (h i.val (mem_natToFinset.mp hi))

theorem natToFinset_isInterEq_iff {n : ℕ} {a b c : Nat}
    (ha : a < 2 ^ n) (hb : b < 2 ^ n) :
    IsInterEq (natToFinset n a) (natToFinset n b) (natToFinset n c) ↔
      flowerMask a b c = true := by
  unfold IsInterEq flowerMask
  rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq]
  have hab : a &&& b < 2 ^ n := lt_of_le_of_lt Nat.and_le_left ha
  have hac : a &&& c < 2 ^ n := lt_of_le_of_lt Nat.and_le_left ha
  have hbc : b &&& c < 2 ^ n := lt_of_le_of_lt Nat.and_le_left hb
  constructor
  · rintro ⟨h1, h2⟩
    rw [← natToFinset_inter, ← natToFinset_inter] at h1 h2
    exact ⟨natToFinset_inj hab hac h1, natToFinset_inj hab hbc h2⟩
  · rintro ⟨h1, h2⟩
    rw [← natToFinset_inter, ← natToFinset_inter, ← natToFinset_inter]
    exact ⟨congrArg (natToFinset n) h1, congrArg (natToFinset n) h2⟩

theorem disjSum_inj {α β : Type*} [DecidableEq α] [DecidableEq β]
    {A₁ A₂ : Finset α} {B₁ B₂ : Finset β}
    (h : A₁.disjSum B₁ = A₂.disjSum B₂) : A₁ = A₂ ∧ B₁ = B₂ := by
  constructor
  · ext x; have hx := Finset.ext_iff.mp h (Sum.inl x); simpa using hx
  · ext y; have hy := Finset.ext_iff.mp h (Sum.inr y); simpa using hy

theorem disjSum_subset_iff {α β : Type*} [DecidableEq α] [DecidableEq β]
    {A₁ A₂ : Finset α} {B₁ B₂ : Finset β} :
    A₁.disjSum B₁ ⊆ A₂.disjSum B₂ ↔ A₁ ⊆ A₂ ∧ B₁ ⊆ B₂ := by
  constructor
  · intro h
    refine ⟨fun x hx => Finset.inl_mem_disjSum.mp (h (Finset.inl_mem_disjSum.mpr hx)),
            fun y hy => Finset.inr_mem_disjSum.mp (h (Finset.inr_mem_disjSum.mpr hy))⟩
  · rintro ⟨hA, hB⟩ z hz
    cases z with
    | inl x => exact Finset.inl_mem_disjSum.mpr (hA (Finset.inl_mem_disjSum.mp hz))
    | inr y => exact Finset.inr_mem_disjSum.mpr (hB (Finset.inr_mem_disjSum.mp hz))

theorem disjSum_inter {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A₁ A₂ : Finset α) (B₁ B₂ : Finset β) :
    A₁.disjSum B₁ ∩ A₂.disjSum B₂ = (A₁ ∩ A₂).disjSum (B₁ ∩ B₂) := by
  ext z; cases z <;> simp

theorem disjSum_isInterEq_iff {α β : Type*} [DecidableEq α] [DecidableEq β]
    {A₁ A₂ A₃ : Finset α} {B₁ B₂ B₃ : Finset β} :
    IsInterEq (A₁.disjSum B₁) (A₂.disjSum B₂) (A₃.disjSum B₃) ↔
      IsInterEq A₁ A₂ A₃ ∧ IsInterEq B₁ B₂ B₃ := by
  unfold IsInterEq
  simp only [disjSum_inter]
  constructor
  · rintro ⟨h1, h2⟩
    have ⟨hA1, hB1⟩ := disjSum_inj h1
    have ⟨hA2, hB2⟩ := disjSum_inj h2
    exact ⟨⟨hA1, hA2⟩, ⟨hB1, hB2⟩⟩
  · rintro ⟨⟨hA1, hA2⟩, ⟨hB1, hB2⟩⟩
    exact ⟨by rw [hA1, hB1], by rw [hA2, hB2]⟩

/-! ### `26`-Point Ground Domain and Set Encoding -/

/-- The `26`-point block ground set: `6` core bits plus two disjoint `10`-point `H` pendants. -/
abbrev Block26Dom : Type := Fin 6 ⊕ (Fin 10 ⊕ Fin 10)

/-- Left port of the `26`-point block (bit `0` of `Fin 6`, corresponding to bit `2` of `X`). -/
def leftPort26 : Block26Dom := Sum.inl 0

/-- Right port of the `26`-point block (bit `1` of `Fin 6`, corresponding to bit `3` of `X`). -/
def rightPort26 : Block26Dom := Sum.inl 1

theorem leftPort26_ne_rightPort26 : leftPort26 ≠ rightPort26 := by decide

theorem card_block26Dom : Fintype.card Block26Dom = 26 := by
  simp [Block26Dom]

/-- Realize `(c, h1, h2)` (`6`-bit core, two `10`-bit pendant projections) in `Block26Dom`. -/
def mkSet26 (c h1 h2 : Nat) : Finset Block26Dom :=
  (natToFinset 6 c).disjSum ((natToFinset 10 h1).disjSum (natToFinset 10 h2))

theorem mkSet26_leftPort_mem (x h1 h2 : Nat) :
    leftPort26 ∈ mkSet26 (x >>> 2) h1 h2 ↔ x.testBit 2 = true := by
  simp [leftPort26, mkSet26]

theorem mkSet26_rightPort_mem (x h1 h2 : Nat) :
    rightPort26 ∈ mkSet26 (x >>> 2) h1 h2 ↔ x.testBit 3 = true := by
  simp [rightPort26, mkSet26, Nat.testBit_shiftRight]

theorem mkSet26_inj {c₁ c₂ a₁ a₂ b₁ b₂ : Nat}
    (hc₁ : c₁ < 64) (hc₂ : c₂ < 64)
    (ha₁ : a₁ < 1024) (ha₂ : a₂ < 1024)
    (hb₁ : b₁ < 1024) (hb₂ : b₂ < 1024)
    (heq : mkSet26 c₁ a₁ b₁ = mkSet26 c₂ a₂ b₂) :
    c₁ = c₂ ∧ a₁ = a₂ ∧ b₁ = b₂ := by
  unfold mkSet26 at heq
  have ⟨hc, hab⟩ := disjSum_inj heq
  have ⟨ha, hb⟩ := disjSum_inj hab
  exact ⟨natToFinset_inj (n := 6) hc₁ hc₂ hc,
         natToFinset_inj (n := 10) ha₁ ha₂ ha,
         natToFinset_inj (n := 10) hb₁ hb₂ hb⟩

theorem mkSet26_subset_iff {c₁ c₂ a₁ a₂ b₁ b₂ : Nat}
    (hc₁ : c₁ < 64) (ha₁ : a₁ < 1024) (hb₁ : b₁ < 1024) :
    mkSet26 c₁ a₁ b₁ ⊆ mkSet26 c₂ a₂ b₂ ↔
      subMask c₁ c₂ = true ∧ subMask a₁ a₂ = true ∧ subMask b₁ b₂ = true := by
  unfold mkSet26
  rw [disjSum_subset_iff, disjSum_subset_iff,
      natToFinset_subset_iff (n := 6) hc₁,
      natToFinset_subset_iff (n := 10) ha₁,
      natToFinset_subset_iff (n := 10) hb₁]

theorem mkSet26_isInterEq_iff {c₁ c₂ c₃ a₁ a₂ a₃ b₁ b₂ b₃ : Nat}
    (hc₁ : c₁ < 64) (hc₂ : c₂ < 64)
    (ha₁ : a₁ < 1024) (ha₂ : a₂ < 1024)
    (hb₁ : b₁ < 1024) (hb₂ : b₂ < 1024) :
    IsInterEq (mkSet26 c₁ a₁ b₁) (mkSet26 c₂ a₂ b₂) (mkSet26 c₃ a₃ b₃) ↔
      flowerMask c₁ c₂ c₃ = true ∧ flowerMask a₁ a₂ a₃ = true ∧ flowerMask b₁ b₂ b₃ = true := by
  unfold mkSet26
  rw [disjSum_isInterEq_iff, disjSum_isInterEq_iff,
      natToFinset_isInterEq_iff (n := 6) hc₁ hc₂,
      natToFinset_isInterEq_iff (n := 10) ha₁ ha₂,
      natToFinset_isInterEq_iff (n := 10) hb₁ hb₂]

/-! ### Bit-Level Lifting Lemmas for `H` and `X` -/

noncomputable def opaqueWrap {α : Type*} (a : α) : α :=
  Classical.choose (⟨a, rfl⟩ : ∃ x, x = a)

theorem opaqueWrap_eq {α : Type*} (a : α) : opaqueWrap a = a :=
  Classical.choose_spec (⟨a, rfl⟩ : ∃ x, x = a)

/-- Opaque `Finset` view of `XList`, preventing WHNF enumeration of the family. -/
noncomputable def XFin : Finset Nat := opaqueWrap XList.toFinset

private theorem XFin_eq : XFin = XList.toFinset := opaqueWrap_eq _

private theorem mem_XFin {x : Nat} : x ∈ XFin ↔ x ∈ XList := by rw [XFin_eq, List.mem_toFinset]

/-- The subset of `11`-bit `H` masks compatible with opposite pendant bit `b` (`m.testBit 0 = !b`). -/
noncomputable def HMasks (b : Bool) : Finset Nat :=
  opaqueWrap (HList.filter (fun m => m.testBit 0 == !b)).toFinset

theorem mem_HMasks {b : Bool} {m : Nat} :
    m ∈ HMasks b ↔ m ∈ HList ∧ m.testBit 0 = !b := by
  simp [HMasks, opaqueWrap_eq]

theorem HMasks_card (b : Bool) : (HMasks b).card = hCount b := by
  rw [HMasks, opaqueWrap_eq]
  rw [List.toFinset_card_of_nodup (H_nodup.filter _)]
  cases b
  · change (HList.filter (fun m => m.testBit 0 == true)).length = 75
    have h := cert_H1_len
    simpa [H1List] using h
  · change (HList.filter (fun m => m.testBit 0 == false)).length = 46
    have h := cert_H0_len
    simpa [H0List] using h

private theorem shift1_lt_1024 {m : Nat} (hm : m ∈ HList) : m >>> 1 < 1024 := by
  have hlt := H_lt hm
  rw [Nat.shiftRight_eq_div_pow]
  omega

private theorem shift2_lt_64 {x : Nat} (hx : x < 256) : x >>> 2 < 64 := by
  rw [Nat.shiftRight_eq_div_pow]
  omega

private theorem shift1_ne_zero {m : Nat} (hm : m ∈ HList) : m >>> 1 ≠ 0 := by
  have hi := H_inter hm hm
  intro h0
  rw [h0] at hi
  exact hi rfl

private theorem subMask_shift1_lift {m₁ m₂ : Nat}
    (h1 : subMask (m₁ >>> 1) (m₂ >>> 1) = true)
    (h0 : m₁.testBit 0 = true → m₂.testBit 0 = true) :
    subMask m₁ m₂ = true := by
  rw [subMask_eq_true_iff] at h1 ⊢
  intro k hk
  cases k with
  | zero => exact h0 hk
  | succ k' =>
    have h' := h1 k'
    simp only [Nat.testBit_shiftRight] at h'
    have hsum : 1 + k' = k' + 1 := Nat.add_comm 1 k'
    rw [hsum] at h'
    exact h' hk

private theorem H_opp_sub_bit {b₁ b₂ : Bool} {m₁ m₂ : Nat}
    (hm₁ : m₁ ∈ HMasks b₁) (hm₂ : m₂ ∈ HMasks b₂)
    (hsub : subMask (m₁ >>> 1) (m₂ >>> 1) = true) :
    (b₁ = true → b₂ = true) ∧ (b₁ = b₂ → m₁ = m₂) := by
  obtain ⟨hH₁, hb₁⟩ := mem_HMasks.mp hm₁
  obtain ⟨hH₂, hb₂⟩ := mem_HMasks.mp hm₂
  constructor
  · intro hb1t
    cases hb2 : b₂
    · have h0 : m₁.testBit 0 = true → m₂.testBit 0 = true := by
        rw [hb₁, hb₂, hb1t, hb2]; simp
      have heq := H_sperner m₁ hH₁ m₂ hH₂ (subMask_shift1_lift hsub h0)
      rw [heq] at hb₁
      rw [hb1t] at hb₁
      rw [hb2] at hb₂
      rw [hb₂] at hb₁
      exact Bool.noConfusion hb₁
    · rfl
  · intro hbeq
    have h0 : m₁.testBit 0 = true → m₂.testBit 0 = true := by
      rw [hb₁, hb₂, hbeq]; intro h; exact h
    exact H_sperner m₁ hH₁ m₂ hH₂ (subMask_shift1_lift hsub h0)

private theorem bool_opp_flower (b₁ b₂ b₃ : Bool) :
    ((b₁ && b₂) = (b₁ && b₃) ∧ (b₁ && b₂) = (b₂ && b₃)) ∨
    (((!b₁) && (!b₂)) = ((!b₁) && (!b₃)) ∧ ((!b₁) && (!b₂)) = ((!b₂) && (!b₃))) := by
  cases b₁ <;> cases b₂ <;> cases b₃ <;> decide

private theorem flowerMask_shift1_lift {m₁ m₂ m₃ : Nat}
    (h1 : flowerMask (m₁ >>> 1) (m₂ >>> 1) (m₃ >>> 1) = true)
    (h0 : (m₁.testBit 0 && m₂.testBit 0) = (m₁.testBit 0 && m₃.testBit 0) ∧
          (m₁.testBit 0 && m₂.testBit 0) = (m₂.testBit 0 && m₃.testBit 0)) :
    flowerMask m₁ m₂ m₃ = true := by
  rw [flowerMask_eq_true_iff] at h1 ⊢
  intro k
  cases k with
  | zero => exact h0
  | succ k' =>
    have h' := h1 k'
    simp only [Nat.testBit_shiftRight] at h'
    have hsum : 1 + k' = k' + 1 := Nat.add_comm 1 k'
    rw [hsum] at h'
    exact h'

/-- DEGKM opposite-port lemma on a single `H` slot: if `flowerMask` holds on the `10`-bit
projections of three `H` masks with opposite bits `b₁, b₂, b₃`, then `(b₁, b₂, b₃)` MUST satisfy
bit-level flower equality, AND if `b₁ = b₂ = b₃` then `m₁ = m₂ = m₃`. -/
private theorem H_opp_flower_bit {b₁ b₂ b₃ : Bool} {m₁ m₂ m₃ : Nat}
    (hm₁ : m₁ ∈ HMasks b₁) (hm₂ : m₂ ∈ HMasks b₂) (hm₃ : m₃ ∈ HMasks b₃)
    (hfl : flowerMask (m₁ >>> 1) (m₂ >>> 1) (m₃ >>> 1) = true) :
    ((b₁ && b₂) = (b₁ && b₃) ∧ (b₁ && b₂) = (b₂ && b₃)) ∧
    (b₁ = b₂ → b₂ = b₃ → m₁ = m₂ ∧ m₂ = m₃) := by
  obtain ⟨hH₁, hb₁⟩ := mem_HMasks.mp hm₁
  obtain ⟨hH₂, hb₂⟩ := mem_HMasks.mp hm₂
  obtain ⟨hH₃, hb₃⟩ := mem_HMasks.mp hm₃
  constructor
  · rcases bool_opp_flower b₁ b₂ b₃ with hpos | hneg
    · exact hpos
    · have h0 : (m₁.testBit 0 && m₂.testBit 0) = (m₁.testBit 0 && m₃.testBit 0) ∧
          (m₁.testBit 0 && m₂.testBit 0) = (m₂.testBit 0 && m₃.testBit 0) := by
        rw [hb₁, hb₂, hb₃]; exact hneg
      obtain ⟨rfl, rfl⟩ := H_strongSF m₁ hH₁ m₂ hH₂ m₃ hH₃ (flowerMask_shift1_lift hfl h0)
      have h12 : (!b₁) = (!b₂) := hb₁.symm.trans hb₂
      have h23 : (!b₂) = (!b₃) := hb₂.symm.trans hb₃
      have e12 : b₁ = b₂ := Bool.not_inj h12
      have e23 : b₂ = b₃ := Bool.not_inj h23
      rw [e12, e23]; exact ⟨rfl, rfl⟩
  · intro e12 e23
    have h0 : (m₁.testBit 0 && m₂.testBit 0) = (m₁.testBit 0 && m₃.testBit 0) ∧
        (m₁.testBit 0 && m₂.testBit 0) = (m₂.testBit 0 && m₃.testBit 0) := by
      rw [hb₁, hb₂, hb₃, e12, e23]; exact ⟨rfl, rfl⟩
    exact H_strongSF m₁ hH₁ m₂ hH₂ m₃ hH₃ (flowerMask_shift1_lift hfl h0)

/-- Two nonempty pendants intersect, ruling out a triple with exactly one empty pendant. -/
private theorem H_inter_kill_0 {m₁ m₂ : Nat} (h₁ : m₁ ∈ HList) (h₂ : m₂ ∈ HList)
    (hfl : flowerMask (m₁ >>> 1) (m₂ >>> 1) 0 = true) : False := by
  unfold flowerMask at hfl
  rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at hfl
  have hzero : ((m₁ >>> 1) &&& (m₂ >>> 1)) = 0 := by simpa using hfl.1
  exact H_inter h₁ h₂ hzero

private theorem subMask_shift2_lift {x₁ x₂ : Nat}
    (hc : subMask (x₁ >>> 2) (x₂ >>> 2) = true)
    (h0 : x₁.testBit 0 = true → x₂.testBit 0 = true)
    (h1 : x₁.testBit 1 = true → x₂.testBit 1 = true) :
    subMask x₁ x₂ = true := by
  rw [subMask_eq_true_iff] at hc ⊢
  intro k hk
  match k with
  | 0 => exact h0 hk
  | 1 => exact h1 hk
  | k' + 2 =>
    have h' := hc k'
    simp only [Nat.testBit_shiftRight] at h'
    have hsum : 2 + k' = k' + 2 := Nat.add_comm 2 k'
    rw [hsum] at h'
    exact h' hk

private theorem flowerMask_shift2_lift {x₁ x₂ x₃ : Nat}
    (hc : flowerMask (x₁ >>> 2) (x₂ >>> 2) (x₃ >>> 2) = true)
    (h0 : (x₁.testBit 0 && x₂.testBit 0) = (x₁.testBit 0 && x₃.testBit 0) ∧
          (x₁.testBit 0 && x₂.testBit 0) = (x₂.testBit 0 && x₃.testBit 0))
    (h1 : (x₁.testBit 1 && x₂.testBit 1) = (x₁.testBit 1 && x₃.testBit 1) ∧
          (x₁.testBit 1 && x₂.testBit 1) = (x₂.testBit 1 && x₃.testBit 1)) :
    flowerMask x₁ x₂ x₃ = true := by
  rw [flowerMask_eq_true_iff] at hc ⊢
  intro k
  match k with
  | 0 => exact h0
  | 1 => exact h1
  | k' + 2 =>
    have h' := hc k'
    simp only [Nat.testBit_shiftRight] at h'
    have hsum : 2 + k' = k' + 2 := Nat.add_comm 2 k'
    rw [hsum] at h'
    exact h'

/-! ### The pure gluing part -/

/-- Fiber of `mainFamily` for a fixed mask `x ∈ XList`. -/
noncomputable def mainFiber (x : Nat) : Finset (Finset Block26Dom) :=
  (HMasks (x.testBit 0) ×ˢ HMasks (x.testBit 1)).image
    (fun p => mkSet26 (x >>> 2) (p.1 >>> 1) (p.2 >>> 1))

/-- The pure gluing part: 104,866 sets. -/
noncomputable def mainFamily : Finset (Finset Block26Dom) :=
  XFin.biUnion mainFiber

theorem mem_mainFamily {S : Finset Block26Dom} :
    S ∈ mainFamily ↔ ∃ x m1 m2, x ∈ XList ∧ m1 ∈ HMasks (x.testBit 0) ∧
      m2 ∈ HMasks (x.testBit 1) ∧ mkSet26 (x >>> 2) (m1 >>> 1) (m2 >>> 1) = S := by
  constructor
  · intro hM
    unfold mainFamily at hM
    rcases Finset.mem_biUnion.mp hM with ⟨x, hx, hSx⟩
    unfold mainFiber at hSx
    rcases Finset.mem_image.mp hSx with ⟨⟨m1, m2⟩, hp, rfl⟩
    rcases Finset.mem_product.mp hp with ⟨hm1, hm2⟩
    exact ⟨x, m1, m2, mem_XFin.mp hx, hm1, hm2, rfl⟩
  · rintro ⟨x, m1, m2, hx, hm1, hm2, rfl⟩
    unfold mainFamily mainFiber
    exact Finset.mem_biUnion.mpr ⟨x, mem_XFin.mpr hx,
      Finset.mem_image.mpr ⟨(m1, m2), Finset.mem_product.mpr ⟨hm1, hm2⟩, rfl⟩⟩

/-- The gluing lemma for the pure gluing part. -/
theorem main_strongSF : IsStrongSF mainFamily := by
  intro S₁ hS₁ S₂ hS₂ S₃ hS₃ hie
  obtain ⟨x₁, m1₁, m2₁, hx₁, hm1₁, hm2₁, rfl⟩ := mem_mainFamily.mp hS₁
  obtain ⟨x₂, m1₂, m2₂, hx₂, hm1₂, hm2₂, rfl⟩ := mem_mainFamily.mp hS₂
  obtain ⟨x₃, m1₃, m2₃, hx₃, hm1₃, hm2₃, rfl⟩ := mem_mainFamily.mp hS₃
  have hc₁ := shift2_lt_64 (X_lt hx₁)
  have ha₁ := shift1_lt_1024 (mem_HMasks.mp hm1₁).1
  have hb₁ := shift1_lt_1024 (mem_HMasks.mp hm2₁).1
  have hc₂ := shift2_lt_64 (X_lt hx₂)
  have ha₂ := shift1_lt_1024 (mem_HMasks.mp hm1₂).1
  have hb₂ := shift1_lt_1024 (mem_HMasks.mp hm2₂).1
  obtain ⟨hflC, hfl1, hfl2⟩ := (mkSet26_isInterEq_iff hc₁ hc₂ ha₁ ha₂ hb₁ hb₂).mp hie
  obtain ⟨hb0, hm1eq⟩ := H_opp_flower_bit hm1₁ hm1₂ hm1₃ hfl1
  obtain ⟨hb1, hm2eq⟩ := H_opp_flower_bit hm2₁ hm2₂ hm2₃ hfl2
  obtain ⟨hx12, hx23⟩ := X_strongSF x₁ hx₁ x₂ hx₂ x₃ hx₃ (flowerMask_shift2_lift hflC hb0 hb1)
  subst hx12 hx23
  obtain ⟨e11, e12⟩ := hm1eq rfl rfl
  obtain ⟨e21, e22⟩ := hm2eq rfl rfl
  rw [e11, e12, e21, e22]; exact ⟨rfl, rfl⟩

/-! ### The extra sets -/

/-- The set with core `t.1` and pendant traces `t.2.1`, `t.2.2`. -/
def realize (t : Tr) : Finset Block26Dom := mkSet26 t.1 t.2.1 t.2.2

/-- The extra sets. -/
noncomputable def extraFamily : Finset (Finset Block26Dom) := extras.toFinset.image realize

/-- The block. -/
noncomputable def block26Family : Finset (Finset Block26Dom) := mainFamily ∪ extraFamily

theorem mem_extraFamily {S : Finset Block26Dom} :
    S ∈ extraFamily ↔ ∃ t ∈ extras, realize t = S := by
  unfold extraFamily
  rw [Finset.mem_image]
  constructor
  · rintro ⟨t, ht, rfl⟩; exact ⟨t, List.mem_toFinset.mp ht, rfl⟩
  · rintro ⟨t, ht, rfl⟩; exact ⟨t, List.mem_toFinset.mpr ht, rfl⟩

theorem extras_bounds {t : Tr} (ht : t ∈ extras) :
    t.1 < 64 ∧ t.2.1 < 1024 ∧ t.2.2 < 1024 := by
  obtain ⟨c, u, v⟩ := t
  have h := allF_spec (show allF _ extras = true from cert_bounds) (c, u, v) ht
  change (Nat.ble (Nat.succ c) 64 &&
    (Nat.ble (Nat.succ u) 1024 && Nat.ble (Nat.succ v) 1024)) = true at h
  simp only [Bool.and_eq_true, Nat.ble_eq] at h
  refine ⟨?_, ?_, ?_⟩ <;> dsimp only <;> omega

private theorem EN_eq : EN = extras.length := lenF_eq extras

private theorem extras_len_le : (flatF extraChunks).length ≤ EN := le_of_eq EN_eq.symm

private theorem lt_EN {i : Nat} {t : Tr} (h : extras[i]? = some t) : i < EN :=
  lt_of_getElem?_eq_some extras_len_le h

theorem fmB_eq (a b c : Nat) : fmB a b c = flowerMask a b c := by
  unfold fmB flowerMask
  change (Nat.beq (a &&& b) (a &&& c) && Nat.beq (a &&& b) (b &&& c)) = _
  rw [Bool.eq_iff_iff]
  simp

/-! #### Pair matrices of the extra sets -/

private theorem TC_testBit {i j : Nat} {a b : Tr} {y : Nat}
    (hi : extras[i]? = some a) (hj : extras[j]? = some b)
    (h : flowerMask y a.1 b.1 = true) : (TC y).testBit (i * EN + j) = true := by
  apply tAnd_testBit extras_len_le hi hj
  intro k _
  have hk := (flowerMask_eq_true_iff _ _ _).mp h k
  unfold accC
  rw [bitB_eq_testBit, bitB_eq_testBit]
  exact hk

private theorem TU_testBit {i j : Nat} {a b : Tr} {y : Nat}
    (hi : extras[i]? = some a) (hj : extras[j]? = some b)
    (h : flowerMask y a.2.1 b.2.1 = true) : (TU y).testBit (i * EN + j) = true := by
  apply tAnd_testBit extras_len_le hi hj
  intro k _
  have hk := (flowerMask_eq_true_iff _ _ _).mp h k
  unfold accU
  rw [bitB_eq_testBit, bitB_eq_testBit]
  exact hk

private theorem TV_testBit {i j : Nat} {a b : Tr} {y : Nat}
    (hi : extras[i]? = some a) (hj : extras[j]? = some b)
    (h : flowerMask y a.2.2 b.2.2 = true) : (TV y).testBit (i * EN + j) = true := by
  apply tAnd_testBit extras_len_le hi hj
  intro k _
  have hk := (flowerMask_eq_true_iff _ _ _).mp h k
  unfold accV
  rw [bitB_eq_testBit, bitB_eq_testBit]
  exact hk

private theorem flowerMask_rot {a b c : Nat} (h : flowerMask a b c = true) :
    flowerMask c a b = true := by
  rw [flowerMask_comm13, flowerMask_comm23] at h
  exact h

/-! #### Three extra sets -/

private theorem eeeGo_spec : ∀ (ws : List Tr) (i₀ : Nat), eeeGo ws i₀ = true →
    ∀ (i : Nat) (t : Tr), ws[i]? = some t →
      tOf t = Nat.shiftLeft 1 ((i₀ + i) * EN + (i₀ + i)) := by
  intro ws
  induction ws with
  | nil => intro _ _ i t h; simp at h
  | cons a ws ih =>
    intro i₀ hgo i t h
    have hgo' : (Nat.beq (tOf a) (Nat.shiftLeft 1 (Nat.add (Nat.mul i₀ EN) i₀)) &&
        eeeGo ws (Nat.succ i₀)) = true := hgo
    rw [Bool.and_eq_true] at hgo'
    cases i with
    | zero =>
      have hat : a = t := by simpa using h
      subst hat
      exact Nat.eq_of_beq_eq_true hgo'.1
    | succ i =>
      have h' : ws[i]? = some t := by simpa using h
      have := ih (Nat.succ i₀) hgo'.2 i t h'
      rw [this]
      have e : Nat.succ i₀ + i = i₀ + (i + 1) := by omega
      rw [e]

private theorem tOf_eq {i : Nat} {t : Tr} (h : extras[i]? = some t) :
    tOf t = Nat.shiftLeft 1 (i * EN + i) := by
  have := eeeGo_spec extras 0 cert_eee i t h
  rwa [Nat.zero_add] at this

private theorem tOf_testBit (c u v n : Nat) :
    (tOf (c, u, v)).testBit n = ((TC c).testBit n && (TU u).testBit n && (TV v).testBit n) := by
  change ((TC c &&& TU u) &&& TV v).testBit n = _
  rw [Nat.testBit_and, Nat.testBit_and]

private theorem extras_idx_inj {i j : Nat} {t : Tr}
    (hi : extras[i]? = some t) (hj : extras[j]? = some t) : i = j := by
  have e : Nat.shiftLeft 1 (i * EN + i) = Nat.shiftLeft 1 (j * EN + j) :=
    (tOf_eq hi).symm.trans (tOf_eq hj)
  have hb : (Nat.shiftLeft 1 (j * EN + j)).testBit (j * EN + j) = true := by
    change (1 <<< (j * EN + j)).testBit (j * EN + j) = true
    rw [Nat.one_shiftLeft, Nat.testBit_two_pow]
    exact decide_eq_true rfl
  rw [← e] at hb
  exact ((pair_idx_inj (lt_EN hj) (lt_EN hi) (one_shiftLeft_testBit hb)).1).symm

theorem extras_nodup : extras.Nodup := by
  rw [List.nodup_iff_getElem?_ne_getElem?]
  intro i j hij hj heq
  have hjt : extras[j]? = some extras[j] := List.getElem?_eq_getElem hj
  have hit : extras[i]? = some extras[j] := heq.trans hjt
  have := extras_idx_inj hit hjt
  omega

private theorem eee_strong {A B C : Finset Block26Dom}
    (hA : A ∈ extraFamily) (hB : B ∈ extraFamily) (hC : C ∈ extraFamily)
    (hf : IsInterEq A B C) : A = B ∧ B = C := by
  obtain ⟨a, ha, rfl⟩ := mem_extraFamily.mp hA
  obtain ⟨b, hb, rfl⟩ := mem_extraFamily.mp hB
  obtain ⟨c, hc, rfl⟩ := mem_extraFamily.mp hC
  obtain ⟨i, hi⟩ := List.getElem?_of_mem ha
  obtain ⟨j, hj⟩ := List.getElem?_of_mem hb
  obtain ⟨l, hl⟩ := List.getElem?_of_mem hc
  obtain ⟨ac, au, av⟩ := extras_bounds ha
  obtain ⟨bc, bu, bv⟩ := extras_bounds hb
  obtain ⟨fc, fu, fv⟩ := (mkSet26_isInterEq_iff ac bc au bu av bv).mp hf
  have hbit : (tOf a).testBit (j * EN + l) = true := by
    obtain ⟨c₀, u₀, v₀⟩ := a
    rw [tOf_testBit, TC_testBit hj hl fc, TU_testBit hj hl fu, TV_testBit hj hl fv]
    rfl
  rw [tOf_eq hi] at hbit
  obtain ⟨hji, hli⟩ := pair_idx_inj (lt_EN hl) (lt_EN hi) (one_shiftLeft_testBit hbit)
  subst hji hli
  have eb : b = a := Option.some.inj (hj.symm.trans hi)
  have ec : c = a := Option.some.inj (hl.symm.trans hi)
  subst eb ec
  exact ⟨rfl, rfl⟩

/-! #### Two extra sets and one set of the pure gluing part -/

private theorem orH_testBit {T : Nat → Nat} {b : Bool} {n : Nat} :
    ∀ (ms : List Nat) (m : Nat), m ∈ ms → m.testBit 0 = !b →
      (T (m >>> 1)).testBit n = true → (orH T b ms).testBit n = true := by
  intro ms
  induction ms with
  | nil => intro m hm; cases hm
  | cons a ms ih =>
    intro m hm hb h
    have e : orH T b (a :: ms) =
        cond (Bool.xor (bitB a 0) b) (T (a >>> 1) ||| orH T b ms) (orH T b ms) := rfl
    rw [e]
    cases hm with
    | head =>
      rw [bitB_eq_testBit, hb]
      have hx : Bool.xor (!b) b = true := by cases b <;> rfl
      rw [hx, Bool.cond_true, Nat.testBit_or, h]
      rfl
    | tail _ hm' =>
      have := ih m hm' hb h
      cases Bool.xor (bitB a 0) b
      · rw [Bool.cond_false]; exact this
      · rw [Bool.cond_true, Nat.testBit_or, this]; exact Bool.or_true _

private theorem eem_absurd {A B C : Finset Block26Dom}
    (hA : A ∈ extraFamily) (hB : B ∈ extraFamily) (hC : C ∈ mainFamily)
    (hf : IsInterEq A B C) : False := by
  obtain ⟨a, ha, rfl⟩ := mem_extraFamily.mp hA
  obtain ⟨b, hb, rfl⟩ := mem_extraFamily.mp hB
  obtain ⟨x, m1, m2, hx, hm1, hm2, rfl⟩ := mem_mainFamily.mp hC
  obtain ⟨i, hi⟩ := List.getElem?_of_mem ha
  obtain ⟨j, hj⟩ := List.getElem?_of_mem hb
  obtain ⟨ac, au, av⟩ := extras_bounds ha
  obtain ⟨bc, bu, bv⟩ := extras_bounds hb
  obtain ⟨fc, fu, fv⟩ := (mkSet26_isInterEq_iff ac bc au bu av bv).mp hf
  have h1 := TC_testBit hi hj (flowerMask_rot fc)
  have h2 := TU_testBit hi hj (flowerMask_rot fu)
  have h3 := TV_testBit hi hj (flowerMask_rot fv)
  obtain ⟨hH1, hb1⟩ := mem_HMasks.mp hm1
  obtain ⟨hH2, hb2⟩ := mem_HMasks.mp hm2
  have hx' := allF_spec (show allF _ XList = true from cert_eem) x hx
  have hz : (TC (x >>> 2) &&& orH TU (bitB x 0) HList) &&& orH TV (bitB x 1) HList = 0 :=
    Nat.eq_of_beq_eq_true hx'
  have hbit : ((TC (x >>> 2) &&& orH TU (bitB x 0) HList) &&&
      orH TV (bitB x 1) HList).testBit (i * EN + j) = true := by
    rw [Nat.testBit_and, Nat.testBit_and, h1,
      orH_testBit HList m1 hH1 (by rw [bitB_eq_testBit]; exact hb1) h2,
      orH_testBit HList m2 hH2 (by rw [bitB_eq_testBit]; exact hb2) h3]
    rfl
  rw [hz, Nat.zero_testBit] at hbit
  exact Bool.noConfusion hbit

/-! #### One extra set and two sets of the pure gluing part -/

private theorem HN_eq : HN = HList.length := lenF_eq HList

private theorem wH_true {u m m' : Nat} {b₂ b₃ : Bool}
    (hm : m ∈ HList) (hm' : m' ∈ HList) (hb : m.testBit 0 = !b₂) (hb' : m'.testBit 0 = !b₃)
    (hf : flowerMask u (m >>> 1) (m' >>> 1) = true) : wH u b₂ b₃ = true := by
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hm
  obtain ⟨j, hj⟩ := List.getElem?_of_mem hm'
  have hP : (flatF [HList]).length ≤ HN := by rw [flatF_singleton, HN_eq]
  have hi' : (flatF [HList])[i]? = some m := by rw [flatF_singleton]; exact hi
  have hj' : (flatF [HList])[j]? = some m' := by rw [flatF_singleton]; exact hj
  have h1 : (TH u).testBit (i * HN + j) = true := by
    apply tAnd_testBit hP hi' hj'
    intro k _
    have hk := (flowerMask_eq_true_iff _ _ _).mp hf k
    rw [Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.add_comm 1 k] at hk
    unfold accH
    rw [bitB_eq_testBit, bitB_eq_testBit]
    exact hk
  have h2 : (blockH b₂ b₃).testBit (i * HN + j) = true := by
    unfold blockH
    rw [rowsFC_testBit (fun w _ => by
      cases Bool.xor (bitB w 0) b₂
      · exact Nat.two_pow_pos HN
      · exact colB_lt _ _ hP) hi' (lt_of_getElem?_eq_some hP hj')]
    have hx : Bool.xor (bitB m 0) b₂ = true := by
      rw [bitB_eq_testBit, hb]; cases b₂ <;> rfl
    rw [hx, Bool.cond_true, colB_testBit hj', bitB_eq_testBit, hb']
    cases b₃ <;> rfl
  unfold wH
  cases hz : Nat.beq (Nat.land (TH u) (blockH b₂ b₃)) 0
  · rfl
  · have h0 : TH u &&& blockH b₂ b₃ = 0 := Nat.eq_of_beq_eq_true hz
    have hbit : (TH u &&& blockH b₂ b₃).testBit (i * HN + j) = true := by
      rw [Nat.testBit_and, h1, h2]; rfl
    rw [h0, Nat.zero_testBit] at hbit
    exact Bool.noConfusion hbit

private theorem emm_absurd {A B C : Finset Block26Dom}
    (hA : A ∈ extraFamily) (hB : B ∈ mainFamily) (hC : C ∈ mainFamily)
    (hf : IsInterEq A B C) : False := by
  obtain ⟨a, ha, rfl⟩ := mem_extraFamily.mp hA
  obtain ⟨x₂, m1, m2, hx₂, hm1, hm2, rfl⟩ := mem_mainFamily.mp hB
  obtain ⟨x₃, m1', m2', hx₃, hm1', hm2', rfl⟩ := mem_mainFamily.mp hC
  obtain ⟨ac, au, av⟩ := extras_bounds ha
  obtain ⟨hH1, hb1⟩ := mem_HMasks.mp hm1
  obtain ⟨hH2, hb2⟩ := mem_HMasks.mp hm2
  obtain ⟨hH1', hb1'⟩ := mem_HMasks.mp hm1'
  obtain ⟨hH2', hb2'⟩ := mem_HMasks.mp hm2'
  obtain ⟨fc, fu, fv⟩ := (mkSet26_isInterEq_iff ac (shift2_lt_64 (X_lt hx₂))
    au (shift1_lt_1024 hH1) av (shift1_lt_1024 hH2)).mp hf
  obtain ⟨c, u, v⟩ := a
  have h := allF_spec (show allF emmOne extras = true from cert_emm) (c, u, v) ha
  change (Nat.beq u 0 || (Nat.beq v 0 ||
      allF (fun x₂ => allF (fun x₃ =>
        !(fmB c (Nat.shiftRight x₂ 2) (Nat.shiftRight x₃ 2)) ||
        !(wH u (bitB x₂ 0) (bitB x₃ 0) && wH v (bitB x₂ 1) (bitB x₃ 1))) XList) XList)) = true
    at h
  rw [Bool.or_eq_true, Bool.or_eq_true] at h
  rcases h with h | h | h
  · have hu : u = 0 := Nat.eq_of_beq_eq_true h
    change flowerMask u (m1 >>> 1) (m1' >>> 1) = true at fu
    rw [hu, flowerMask_comm13] at fu
    exact H_inter_kill_0 hH1' hH1 fu
  · have hv : v = 0 := Nat.eq_of_beq_eq_true h
    change flowerMask v (m2 >>> 1) (m2' >>> 1) = true at fv
    rw [hv, flowerMask_comm13] at fv
    exact H_inter_kill_0 hH2' hH2 fv
  · have h' := allF_spec (allF_spec h x₂ hx₂) x₃ hx₃
    have e1 : fmB c (Nat.shiftRight x₂ 2) (Nat.shiftRight x₃ 2) = true := by
      rw [fmB_eq]; exact fc
    have e2 : wH u (bitB x₂ 0) (bitB x₃ 0) = true :=
      wH_true hH1 hH1' (by rw [bitB_eq_testBit]; exact hb1)
        (by rw [bitB_eq_testBit]; exact hb1') fu
    have e3 : wH v (bitB x₂ 1) (bitB x₃ 1) = true :=
      wH_true hH2 hH2' (by rw [bitB_eq_testBit]; exact hb2)
        (by rw [bitB_eq_testBit]; exact hb2') fv
    rw [e1, e2, e3] at h'
    exact Bool.noConfusion h'

/-! ### The block is strongly sunflower-free -/

private theorem isInterEq_swap12 {α : Type*} [DecidableEq α] {A B C : Finset α}
    (h : IsInterEq A B C) : IsInterEq B A C := by
  unfold IsInterEq at h ⊢
  rw [Finset.inter_comm B A]
  exact ⟨h.2, h.1⟩

private theorem isInterEq_swap23 {α : Type*} [DecidableEq α] {A B C : Finset α}
    (h : IsInterEq A B C) : IsInterEq A C B := by
  unfold IsInterEq at h ⊢
  rw [Finset.inter_comm C B]
  exact ⟨h.1.symm, h.1.symm.trans h.2⟩

theorem block26_strongSF : IsStrongSF block26Family := by
  intro A hA B hB C hC hf
  rcases Finset.mem_union.mp hA with ha | ha
  · rcases Finset.mem_union.mp hB with hb | hb
    · rcases Finset.mem_union.mp hC with hc | hc
      · exact main_strongSF A ha B hb C hc hf
      · exact (emm_absurd hc ha hb (isInterEq_swap12 (isInterEq_swap23 hf))).elim
    · rcases Finset.mem_union.mp hC with hc | hc
      · exact (emm_absurd hb ha hc (isInterEq_swap12 hf)).elim
      · exact (eem_absurd hb hc ha (isInterEq_swap23 (isInterEq_swap12 hf))).elim
  · rcases Finset.mem_union.mp hB with hb | hb
    · rcases Finset.mem_union.mp hC with hc | hc
      · exact (emm_absurd ha hb hc hf).elim
      · exact (eem_absurd ha hc hb (isInterEq_swap23 hf)).elim
    · rcases Finset.mem_union.mp hC with hc | hc
      · exact (eem_absurd ha hb hc hf).elim
      · exact eee_strong ha hb hc hf

theorem block26_sperner : IsSperner block26Family := by
  intro A hA B hB h
  exact (block26_strongSF A hA A hA B hB (by
    simp [IsInterEq, Finset.inter_eq_left.mpr h])).2

private theorem disj_main_extra : Disjoint mainFamily extraFamily := by
  apply Finset.disjoint_left.mpr
  intro S hs ht
  exact eem_absurd ht ht hs ⟨rfl, rfl⟩

/-- The verified `26`-point `2`-port Sperner strongly `3`-sunflower-free block. -/
noncomputable def block26 : TwoPortBlock Block26Dom where
  family := block26Family
  lp := leftPort26
  rp := rightPort26
  lp_ne_rp := leftPort26_ne_rightPort26
  sperner := block26_sperner
  strongSF := block26_strongSF

/-! ### Port counts -/

private theorem main_eq_imp_x {x₁ x₂ m1₁ m2₁ m1₂ m2₂ : Nat}
    (hx₁ : x₁ ∈ XList) (hx₂ : x₂ ∈ XList)
    (hm1₁ : m1₁ ∈ HMasks (x₁.testBit 0)) (hm2₁ : m2₁ ∈ HMasks (x₁.testBit 1))
    (hm1₂ : m1₂ ∈ HMasks (x₂.testBit 0)) (hm2₂ : m2₂ ∈ HMasks (x₂.testBit 1))
    (heq : mkSet26 (x₁ >>> 2) (m1₁ >>> 1) (m2₁ >>> 1) =
           mkSet26 (x₂ >>> 2) (m1₂ >>> 1) (m2₂ >>> 1)) :
    x₁ = x₂ ∧ m1₁ = m1₂ ∧ m2₁ = m2₂ := by
  have hc₁ := shift2_lt_64 (X_lt hx₁)
  have ha₁ := shift1_lt_1024 (mem_HMasks.mp hm1₁).1
  have hb₁ := shift1_lt_1024 (mem_HMasks.mp hm2₁).1
  obtain ⟨hsubC, hsub1, hsub2⟩ := (mkSet26_subset_iff hc₁ ha₁ hb₁).mp heq.subset
  obtain ⟨h0, h1eq⟩ := H_opp_sub_bit hm1₁ hm1₂ hsub1
  obtain ⟨h1, h2eq⟩ := H_opp_sub_bit hm2₁ hm2₂ hsub2
  have hxeq := X_sperner x₁ hx₁ x₂ hx₂ (subMask_shift2_lift hsubC h0 h1)
  subst hxeq
  exact ⟨rfl, h1eq rfl, h2eq rfl⟩

private theorem foldl_add_shift {α : Type*} (xs : List α) (f : α → Nat) (acc : Nat) :
    xs.foldl (fun a x => a + f x) acc = acc + xs.foldl (fun a x => a + f x) 0 := by
  induction xs generalizing acc with
  | nil => simp
  | cons x rest ih =>
    simp only [List.foldl_cons]
    rw [ih (acc + f x), ih (0 + f x)]
    omega

private theorem foldl_ite_eq_sum {xs : List Nat} (hnd : xs.Nodup) (P : Nat → Bool) (w : Nat → Nat) :
    xs.foldl (fun acc x => if P x then acc + w x else acc) 0 =
      xs.toFinset.sum (fun x => if P x then w x else 0) := by
  have h1 : ∀ acc, xs.foldl (fun a x => if P x then a + w x else a) acc =
      xs.foldl (fun a x => a + if P x then w x else 0) acc := by
    intro acc
    congr 1
    funext a x
    cases P x <;> simp
  rw [h1]
  clear h1
  induction xs with
  | nil => simp
  | cons x rest ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.foldl_cons, List.toFinset_cons]
    rw [foldl_add_shift rest (fun y => if P y then w y else 0) (0 + if P x then w x else 0),
        ih hnd.2, Finset.sum_insert (by simpa using hnd.1)]
    omega

private theorem portPred_mkSet26 (x h1 h2 : Nat) (p q : Bool) :
    (decide (leftPort26 ∈ mkSet26 (x >>> 2) h1 h2) == p &&
     decide (rightPort26 ∈ mkSet26 (x >>> 2) h1 h2) == q) =
    ((x.testBit 2 == p) && (x.testBit 3 == q)) := by
  have hL : decide (leftPort26 ∈ mkSet26 (x >>> 2) h1 h2) = x.testBit 2 := by
    cases hb : x.testBit 2 <;> simp [mkSet26_leftPort_mem, hb]
  have hR : decide (rightPort26 ∈ mkSet26 (x >>> 2) h1 h2) = x.testBit 3 := by
    cases hb : x.testBit 3 <;> simp [mkSet26_rightPort_mem, hb]
  rw [hL, hR]

private theorem mainFamily_port_card (p q : Bool) :
    (mainFamily.filter (fun S =>
      decide (leftPort26 ∈ S) == p && decide (rightPort26 ∈ S) == q)).card =
    XList.foldl (fun acc x =>
      if (x.testBit 2 == p) && (x.testBit 3 == q) then
        acc + hCount (x.testBit 0) * hCount (x.testBit 1)
      else acc) 0 := by
  rw [foldl_ite_eq_sum X_nodup, ← XFin_eq]
  unfold mainFamily
  rw [Finset.filter_biUnion, Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro x hx
    have hxX : x ∈ XList := mem_XFin.mp hx
    by_cases hcond : ((x.testBit 2 == p) && (x.testBit 3 == q)) = true
    · simp only [hcond, ↓reduceIte]
      have hfilt : (mainFiber x).filter (fun S =>
          decide (leftPort26 ∈ S) == p && decide (rightPort26 ∈ S) == q) = mainFiber x := by
        apply Finset.filter_true_of_mem
        intro S hS
        unfold mainFiber at hS
        rcases Finset.mem_image.mp hS with ⟨pr, _, rfl⟩
        rw [portPred_mkSet26]; exact hcond
      rw [hfilt, mainFiber, Finset.card_image_of_injOn]
      · rw [Finset.card_product, HMasks_card, HMasks_card]
      · intro p₁ hp₁ p₂ hp₂ heq
        rcases Finset.mem_product.mp hp₁ with ⟨h1₁, h2₁⟩
        rcases Finset.mem_product.mp hp₂ with ⟨h1₂, h2₂⟩
        obtain ⟨_, e1, e2⟩ := main_eq_imp_x hxX hxX h1₁ h2₁ h1₂ h2₂ heq
        exact Prod.ext e1 e2
    · have hfilt : (mainFiber x).filter (fun S =>
          decide (leftPort26 ∈ S) == p && decide (rightPort26 ∈ S) == q) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro S hS
        unfold mainFiber at hS
        rcases Finset.mem_image.mp hS with ⟨pr, _, rfl⟩
        rw [portPred_mkSet26]; exact hcond
      rw [hfilt, Finset.card_empty]
      simp [hcond]
  · intro x₁ hx₁ x₂ hx₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro S hS₁ hS₂
    have h1 := (Finset.mem_filter.mp hS₁).1
    have h2 := (Finset.mem_filter.mp hS₂).1
    unfold mainFiber at h1 h2
    rcases Finset.mem_image.mp h1 with ⟨⟨m1₁, m2₁⟩, hp₁, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨⟨m1₂, m2₂⟩, hp₂, heq⟩
    rcases Finset.mem_product.mp hp₁ with ⟨hm1₁, hm2₁⟩
    rcases Finset.mem_product.mp hp₂ with ⟨hm1₂, hm2₂⟩
    exact hne (main_eq_imp_x (mem_XFin.mp hx₁) (mem_XFin.mp hx₂)
      hm1₁ hm2₁ hm1₂ hm2₂ heq.symm).1

private theorem realize_port (t : Tr) (p q : Bool) :
    (decide (leftPort26 ∈ realize t) == p && decide (rightPort26 ∈ realize t) == q) =
      portB p q t := by
  have hL : decide (leftPort26 ∈ realize t) = t.1.testBit 0 := by
    cases hb : t.1.testBit 0 <;> simp [leftPort26, realize, mkSet26, hb]
  have hR : decide (rightPort26 ∈ realize t) = t.1.testBit 1 := by
    cases hb : t.1.testBit 1 <;> simp [rightPort26, realize, mkSet26, hb]
  unfold portB
  rw [hL, hR, bitB_eq_testBit, bitB_eq_testBit]
  cases t.1.testBit 0 <;> cases t.1.testBit 1 <;> cases p <;> cases q <;> rfl

private theorem realize_injOn {a b : Tr} (ha : a ∈ extras) (hb : b ∈ extras)
    (h : realize a = realize b) : a = b := by
  obtain ⟨ac, au, av⟩ := extras_bounds ha
  obtain ⟨bc, bu, bv⟩ := extras_bounds hb
  obtain ⟨e1, e2, e3⟩ := mkSet26_inj ac bc au bu av bv h
  exact Prod.ext e1 (Prod.ext e2 e3)

private theorem extraFamily_port_card (p q : Bool) :
    (extraFamily.filter (fun S =>
      decide (leftPort26 ∈ S) == p && decide (rightPort26 ∈ S) == q)).card =
    extraPort p q := by
  unfold extraFamily extraPort
  rw [Finset.filter_image, Finset.card_image_of_injOn]
  · have hset : extras.toFinset.filter (fun t =>
        (decide (leftPort26 ∈ realize t) == p && decide (rightPort26 ∈ realize t) == q) = true)
        = (extras.filter (portB p q)).toFinset := by
      ext t
      rw [Finset.mem_filter, List.mem_toFinset, List.mem_toFinset, List.mem_filter, realize_port]
    rw [hset, List.toFinset_card_of_nodup (extras_nodup.filter _), countF_eq]
  · intro a ha b hb h
    exact realize_injOn (List.mem_toFinset.mp (Finset.mem_filter.mp ha).1)
      (List.mem_toFinset.mp (Finset.mem_filter.mp hb).1) h

theorem block26_portCount_eq (p q : Bool) :
    block26.portCount p q = totalPortCount p q + extraPort p q := by
  unfold TwoPortBlock.portCount block26 block26Family totalPortCount
  dsimp only
  rw [Finset.filter_union, Finset.card_union_of_disjoint
    (disj_main_extra.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
    mainFamily_port_card, extraFamily_port_card]

theorem block26_port_00 : block26.portCount false false = blockN00 := by
  rw [block26_portCount_eq, cert_port_00, cert_extraPort_00]; decide +kernel

theorem block26_port_01 : block26.portCount false true = blockN01 := by
  rw [block26_portCount_eq, cert_port_01, cert_extraPort_01]; decide +kernel

theorem block26_port_10 : block26.portCount true false = blockN10 := by
  rw [block26_portCount_eq, cert_port_10, cert_extraPort_10]; decide +kernel

theorem block26_port_11 : block26.portCount true true = blockN11 := by
  rw [block26_portCount_eq, cert_port_11, cert_extraPort_11]; decide +kernel

theorem card_block26Family : block26Family.card = blockCard := by
  have total (B : TwoPortBlock Block26Dom) :
      (B.portCount false false + B.portCount false true) +
      (B.portCount true false + B.portCount true true) = B.family.card := by
    rw [B.row_sum, B.row_sum, card_split_port]
  change block26.family.card = _
  rw [← total, block26_port_00, block26_port_01, block26_port_10, block26_port_11]
  decide +kernel

end C49aSunflower.Block26
