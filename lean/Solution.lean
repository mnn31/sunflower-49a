module

public import C49a.Defs
import C49a.Asymptotics
import C49a.Block26

/-!
# A lower bound for the Erdős-Szemerédi 3-sunflower-free capacity

`Block26` is the pure gluing part of G. Du's 26-point block together with the extra sets
listed in `C49a.Extras`. Applying the chain estimate to its four port counts gives the
bound below. The statement is the one in `Challenge.lean`.
-/

@[expose] public section

namespace C49aSunflower

open C49aSunflower.Asymptotics C49aSunflower.Block26

/-- The chain rate bounds the capacity from below, and eventually `f(n) > recordBound ^ n`. -/
theorem c49a_sunflower_lower_bound :
    transferPerronRoot ^ ((24 : ℝ)⁻¹) ≤ sunflowerCapacity ∧
    recordBound < sunflowerCapacity ∧
    ∀ᶠ n : ℕ in Filter.atTop, recordBound ^ n < (maxSunflowerFree n : ℝ) :=
  targetStatement_of_block26 block26 card_block26Dom
    block26_port_00 block26_port_01 block26_port_10 block26_port_11

/-- Corollary: exact radical lower bound `ρ(M)^(1/24) ≤ C_49`. -/
theorem transferPerronRoot_le_sunflowerCapacity :
    transferPerronRoot ^ ((24 : ℝ)⁻¹) ≤ sunflowerCapacity :=
  c49a_sunflower_lower_bound.1

/-- Corollary: strict rational bound `recordBound < C_49`. -/
theorem sunflowerCapacity_gt_recordBound :
    recordBound < sunflowerCapacity :=
  c49a_sunflower_lower_bound.2.1

/-- Corollary: for all sufficiently large `n`, `f(n) > recordBound ^ n`. -/
theorem eventually_recordBound_pow_lt_maxSunflowerFree :
    ∀ᶠ n : ℕ in Filter.atTop, recordBound ^ n < (maxSunflowerFree n : ℝ) :=
  c49a_sunflower_lower_bound.2.2

end C49aSunflower
