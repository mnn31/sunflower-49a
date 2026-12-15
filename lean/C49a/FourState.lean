module

public import C49a.Walk
public import C49a.Asymptotics

/-!
# The four-state construction of willk30

States `0, 1` are the two ordinary states of the opposite-port chain; `2, 3` are the extra states.
There are twelve edge labels; label `a` goes from `src a` to `dst a` and carries `size a` words on
24 points. Labels `0..3` are the base block split by its port bits, labels `4..11` are new.

| label | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| src | 0 | 1 | 0 | 1 | 2 | 0 | 2 | 2 | 3 | 3 | 3 | 2 |
| dst | 1 | 1 | 0 | 0 | 0 | 2 | 2 | 3 | 0 | 2 | 3 | 1 |
| size | 16048 | 26497 | 26497 | 36688 | 2635 | 18 | 10457 | 9088 | 10 | 29869 | 26497 | 20 |

A walk starts and ends in `{0, 1}`. Its set is: one bit (present iff the start state is `1`), the
words, one bit (present iff the end state is `0`). Walks of length `k` live on `24 k + 2` points.

This file proves, for ANY twelve word families with these sizes that satisfy the local step
condition `StepOK` for the invariant `R4` below:

* `C_49 ≥ λ^(1/24)` with `λ = 50762.38807538765`,
* `C_49 > 1.570595149478801`,
* `f(n) > 1.570595149478801^n` for all large `n`.

The local step condition for the actual word lists is a finite check over the 1,728 ordered label
triples (it is verified by the external programs in `collab/replay/`); its kernel verification is
not part of this file (see `collab/LEAN.md`).
-/

@[expose] public section

namespace C49aSunflower.FourState

open C49aSunflower.Gluing C49aSunflower.Walk C49aSunflower.Asymptotics

/-- Source state of each label. -/
def src4 : Fin 12 → Fin 4 := ![0, 1, 0, 1, 2, 0, 2, 2, 3, 3, 3, 2]
/-- Target state of each label. -/
def dst4 : Fin 12 → Fin 4 := ![1, 1, 0, 0, 0, 2, 2, 3, 0, 2, 3, 1]
/-- Number of words of each label. -/
def size4 : Fin 12 → ℕ :=
  ![16048, 26497, 26497, 36688, 2635, 18, 10457, 9088, 10, 29869, 26497, 20]

/-- Start gadget: one point, present iff the start state is `1`. -/
def start4 (s : Fin 4) : Finset Unit := if s = 1 then {()} else ∅
/-- End gadget: one point, present iff the end state is `0`. -/
def stop4 (s : Fin 4) : Finset Unit := if s = 0 then {()} else ∅

/-- The walk model for given word families. -/
def model (W : Fin 12 → Finset (Finset (Fin 24))) : Model (Fin 4) (Fin 12) (Fin 24) Unit Unit where
  src := src4
  dst := dst4
  words := W
  start := start4
  stop := stop4
  S0 := {0, 1}
  S1 := {0, 1}

/-- The 34 ordered state triples reachable from the start (computed by `collab/replay/proof.py`). -/
def R4set : Finset (Fin 4 × Fin 4 × Fin 4) :=
  {(0, 0, 0), (0, 0, 1), (0, 0, 3), (0, 1, 0), (0, 1, 2), (0, 2, 1), (0, 2, 2), (0, 2, 3),
   (0, 3, 0), (0, 3, 2), (1, 0, 0), (1, 0, 2), (1, 1, 1), (1, 2, 0), (1, 2, 2), (1, 3, 3),
   (2, 0, 1), (2, 0, 2), (2, 0, 3), (2, 1, 0), (2, 1, 2), (2, 2, 0), (2, 2, 1), (2, 2, 2),
   (2, 2, 3), (2, 3, 0), (2, 3, 2), (3, 0, 0), (3, 0, 2), (3, 1, 3), (3, 2, 0), (3, 2, 2),
   (3, 3, 1), (3, 3, 3)}

/-- The invariant. -/
def R4 (a b c : Fin 4) : Prop := (a, b, c) ∈ R4set

theorem isInterEq_unit_iff (A B C : Finset Unit) :
    IsInterEq A B C ↔ ¬ (A.Nonempty ∧ B.Nonempty ∧ ¬ C.Nonempty) ∧
      ¬ (A.Nonempty ∧ ¬ B.Nonempty ∧ C.Nonempty) ∧ ¬ (¬ A.Nonempty ∧ B.Nonempty ∧ C.Nonempty) := by
  have key : ∀ X : Finset Unit, X = ∅ ∨ X = {()} := by
    intro X
    rcases Finset.eq_empty_or_nonempty X with h | ⟨u, hu⟩
    · exact Or.inl h
    · right; ext v; simp [show v = u from rfl, hu]
  rcases key A with rfl | rfl <;> rcases key B with rfl | rfl <;> rcases key C with rfl | rfl <;>
    simp [IsInterEq]

theorem startOK (W : Fin 12 → Finset (Finset (Fin 24))) : StartOK (model W) R4 := by
  intro s₁ h₁ s₂ h₂ s₃ h₃ hI
  simp only [model, Finset.mem_insert, Finset.mem_singleton] at h₁ h₂ h₃
  rw [isInterEq_unit_iff] at hI
  rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> rcases h₃ with rfl | rfl <;>
    simp_all [model, start4, R4, R4set]

theorem stopOK (W : Fin 12 → Finset (Finset (Fin 24))) : StopOK (model W) R4 := by
  intro t₁ t₂ t₃ hR h₁ h₂ h₃ hI
  simp only [model, Finset.mem_insert, Finset.mem_singleton] at h₁ h₂ h₃
  rw [isInterEq_unit_iff] at hI
  rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> rcases h₃ with rfl | rfl <;>
    simp_all [model, stop4, R4, R4set]

/-- Data of the construction: twelve word families of the right sizes satisfying the local
step condition. -/
structure Data where
  W : Fin 12 → Finset (Finset (Fin 24))
  card_W : ∀ a, (W a).card = size4 a
  step : StepOK (model W) R4

/-- Collatz-Wielandt vector (integers, about `10^22`). -/
def cwVec : Fin 4 → ℕ :=
  ![6613984974756779895984, 10000000000000000000000, 606229847578526079961,
    748952339464293272810]

/-- `λ = 50762.38807538765`. -/
noncomputable def lam4 : ℝ := (5076238807538765 : ℝ) / 10 ^ 11

/-- The new rational bound `1.570595149478801`. -/
noncomputable def recordBound4 : ℝ := (1570595149478801 : ℝ) / 10 ^ 15

/-- Integer form of `λ v ≤ M v`, one inequality per state. -/
theorem cw_nat : ∀ s : Fin 4, 5076238807538765 * cwVec s ≤
    10 ^ 11 * ∑ a ∈ Finset.univ.filter (fun a => src4 a = s), size4 a * cwVec (dst4 a) := by
  decide

theorem cw_real (D : Data) (s : Fin 4) : lam4 * (cwVec s : ℝ) ≤
    ∑ a ∈ Finset.univ.filter (fun a => (model D.W).src a = s),
      (((model D.W).words a).card : ℝ) * (cwVec ((model D.W).dst a) : ℝ) := by
  show lam4 * (cwVec s : ℝ) ≤
    ∑ a ∈ Finset.univ.filter (fun a => src4 a = s), ((D.W a).card : ℝ) * (cwVec (dst4 a) : ℝ)
  simp only [D.card_W]
  have h' : ((5076238807538765 * cwVec s : ℕ) : ℝ) ≤
      ((10 ^ 11 * ∑ a ∈ Finset.univ.filter (fun a => src4 a = s), size4 a * cwVec (dst4 a) : ℕ) : ℝ) := by
    exact_mod_cast cw_nat s
  push_cast at h'
  unfold lam4
  rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num)]
  linarith

theorem ret_nat : ∀ s : Fin 4,
    1 ≤ ∑ a ∈ Finset.univ.filter (fun a => src4 a = s ∧ (dst4 a = 0 ∨ dst4 a = 1)), size4 a := by
  decide

theorem ret (D : Data) (s : Fin 4) :
    1 ≤ ∑ a ∈ Finset.univ.filter (fun a => (model D.W).src a = s ∧ (model D.W).dst a ∈ (model D.W).S1),
      ((model D.W).words a).card := by
  have h := ret_nat s
  simpa [model, D.card_W] using h

theorem cwVec_le (s : Fin 4) : (cwVec s : ℝ) ≤ 10 ^ 22 := by
  have : cwVec s ≤ 10 ^ 22 := by revert s; decide
  exact_mod_cast this

theorem lam4_ge_one : 1 ≤ lam4 := by unfold lam4; rw [le_div_iff₀ (by norm_num)]; norm_num

/-- `q^24 < λ`, exactly. -/
theorem recordBound4_pow24_lt_lam4 : recordBound4 ^ 24 < lam4 := by
  unfold recordBound4 lam4
  rw [div_pow, div_lt_div_iff₀ (by positivity) (by norm_num)]
  norm_num

theorem recordBound4_lt_rpow : recordBound4 < lam4 ^ ((24 : ℝ)⁻¹) := by
  have hq : 0 < recordBound4 := by unfold recordBound4; positivity
  have h := recordBound4_pow24_lt_lam4
  have h1 : (recordBound4 ^ 24) ^ ((24 : ℝ)⁻¹) < lam4 ^ ((24 : ℝ)⁻¹) :=
    Real.rpow_lt_rpow (by positivity) h (by norm_num)
  have h2 : (recordBound4 ^ 24) ^ ((24 : ℝ)⁻¹) = recordBound4 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq.le]; norm_num
  rwa [h2] at h1

/-- The chain bound: `C₁ λ^(k+1) ≤ f(24 (k+1) + 2)`. -/
theorem chain_lower (D : Data) : ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ k : ℕ,
    C₁ * lam4 ^ (k + 1) ≤ (maxSunflowerFree (24 * (k + 1) + 2) : ℝ) := by
  have hlam : 0 < lam4 := lt_of_lt_of_le one_pos lam4_ge_one
  set sv : ℝ := ∑ s ∈ (model D.W).S0, (cwVec s : ℝ)
  have hsv : 0 < sv := by
    simp only [sv, model]
    rw [Finset.sum_pair (by decide)]
    simp [cwVec]
    norm_num
  refine ⟨sv / (10 ^ 22 * lam4), by positivity, fun k => ?_⟩
  have hlow := card_endWalks_lower (D := model D.W) (v := fun s => (cwVec s : ℝ)) (lam := lam4)
    (V := 10 ^ 22) hlam.le (by norm_num) cwVec_le (cw_real D) (ret D) k
  have hf := endWalks_le_maxSunflowerFree (model D.W) (startOK D.W) D.step (stopOK D.W) (k + 1)
  simp only [Fintype.card_unit, Fintype.card_fin] at hf
  have hf' : ((endWalks (model D.W) (k + 1)).card : ℝ) ≤
      (maxSunflowerFree (24 * (k + 1) + 2) : ℝ) := by
    have : 1 + (k + 1) * 24 + 1 = 24 * (k + 1) + 2 := by ring
    rw [this] at hf
    exact_mod_cast hf
  refine le_trans (le_of_eq ?_) (le_trans hlow hf')
  field_simp
  ring

/-- Main theorem for the four-state construction, given its data. -/
theorem four_state_lower_bound (D : Data) :
    lam4 ^ ((24 : ℝ)⁻¹) ≤ sunflowerCapacity ∧
    recordBound4 < sunflowerCapacity ∧
    ∀ᶠ n : ℕ in Filter.atTop, recordBound4 ^ n < (maxSunflowerFree n : ℝ) := by
  obtain ⟨C₁, hC₁, hchain⟩ := chain_lower D
  obtain ⟨C₂, hC₂, hall⟩ := all_n_lower_of_chain lam4_ge_one hC₁ hchain
  have hr : 0 < lam4 ^ ((24 : ℝ)⁻¹) :=
    Real.rpow_pos_of_pos (lt_of_lt_of_le one_pos lam4_ge_one) _
  have hcap := le_sunflowerCapacity_of_exp_lower hC₂ hr hall
  refine ⟨hcap, lt_of_lt_of_le recordBound4_lt_rpow hcap, ?_⟩
  exact eventually_pow_lt_maxSunflowerFree hC₂ (by unfold recordBound4; positivity)
    recordBound4_lt_rpow hall

end C49aSunflower.FourState
