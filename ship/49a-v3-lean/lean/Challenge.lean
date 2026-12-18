module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Challenge: Lower Bound `C_49a > 1.571642688886` on the Erdős–Szemerédi `3`-Sunflower-Free Capacity

Definitions for `teorth/optimizationproblems` constant `49a`:
- Three distinct sets `A, B, C ⊆ Fin n` form a `3`-sunflower (Δ-system) if
  `A ∩ B = A ∩ C = B ∩ C`.
- A family `F` of subsets of `Fin n` is `3`-sunflower-free if it contains no `3`-sunflower.
- `maxSunflowerFree n` is the maximum cardinality `f(n)` of a `3`-sunflower-free family
  `F ⊆ 2^(Fin n)`.
- `sunflowerCapacity` is the Erdős–Szemerédi `3`-sunflower-free capacity
  `C_49a = limsup_{n → ∞} f(n)^(1/n)`.
-/

@[expose] public section

namespace C49aSunflower

/-- Three subsets `A, B, C` of `Fin n` form a `3`-sunflower (Δ-system) if they are pairwise
distinct and all three pairwise intersections coincide. -/
def IsThreeSunflower {n : ℕ} (A B C : Finset (Fin n)) : Prop :=
  A ≠ B ∧ A ≠ C ∧ B ≠ C ∧ A ∩ B = A ∩ C ∧ A ∩ B = B ∩ C

/-- A family `F` of subsets of `Fin n` is `3`-sunflower-free if it contains no `3`-sunflower. -/
def IsThreeSunflowerFree {n : ℕ} (F : Finset (Finset (Fin n))) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, ∀ C ∈ F, ¬ IsThreeSunflower A B C

/-- `maxSunflowerFree n` is the maximum cardinality `f(n)` of a `3`-sunflower-free family of
subsets of `Fin n`. -/
noncomputable def maxSunflowerFree (n : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ F : Finset (Finset (Fin n)), IsThreeSunflowerFree F ∧ F.card = k}

/-- The Erdős–Szemerédi `3`-sunflower-free capacity
`C_49a = limsup_{n → ∞} f(n)^(1/n)`. -/
noncomputable def sunflowerCapacity : ℝ :=
  Filter.limsup (fun n : ℕ => (maxSunflowerFree n : ℝ) ^ ((n : ℝ)⁻¹)) Filter.atTop

/-- Certified rational lower bound `1571642688886 / 10^12`. -/
noncomputable def recordBound : ℝ :=
  (1571642688886 : ℝ) / (10 ^ 12 : ℝ)

/-- Main theorem for `teorth/optimizationproblems` constant `C_49a`:
`recordBound < sunflowerCapacity`, and for all sufficiently large `n`,
`recordBound ^ n < maxSunflowerFree n`. -/
theorem c49a_sunflower_lower_bound :
    recordBound < sunflowerCapacity ∧
    ∀ᶠ n : ℕ in Filter.atTop, recordBound ^ n < (maxSunflowerFree n : ℝ) := by
  sorry

end C49aSunflower
