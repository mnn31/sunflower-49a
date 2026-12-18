module

public import C49a.Data
public import C49a.Automaton
public import C49a.Check4
public import C49a.Check5
import Mathlib.Tactic.FinCases

@[expose] public section

namespace C49aSunflower.Proof

open C49aSunflower C49aSunflower.Gluing C49aSunflower.Trie15 C49aSunflower.Automaton C49aSunflower.Data

theorem clean_edges : ∀ i j : State, safe 15 (edge i j) = true := by decide +kernel
theorem sizes_eq : ∀ i j : State, size (edge i j) = M i j := by decide +kernel
theorem allowed_diag : ∀ i : State, allowed i i i := by decide +kernel
theorem allowed_symm_12 : ∀ i j k : State, allowed i j k → allowed j i k := by decide +kernel
theorem allowed_symm_23 : ∀ i j k : State, allowed i j k → allowed i k j := by decide +kernel

theorem checkOrdered_spec {i j k a b c : State}
    (hm1 : M i a ≠ 0) (hm2 : M j b ≠ 0) (hm3 : M k c ≠ 0)
    (h12 : eIdx i a ≤ eIdx j b) (h23 : eIdx j b ≤ eIdx k c)
    (hallow : allowed i j k) :
    checkOne i j k a b c = true := by
  have hlt : (eIdx i a + eIdx j b + 2 * eIdx k c) % 6 < 6 := Nat.mod_lt _ (by omega)
  match h : (eIdx i a + eIdx j b + 2 * eIdx k c) % 6 with
  | 0 => exact checkOrderedShard_spec checkOrdered_shard0 hm1 hm2 hm3 h12 h23 hallow h
  | 1 => exact checkOrderedShard_spec checkOrdered_shard1 hm1 hm2 hm3 h12 h23 hallow h
  | 2 => exact checkOrderedShard_spec checkOrdered_shard2 hm1 hm2 hm3 h12 h23 hallow h
  | 3 => exact checkOrderedShard_spec checkOrdered_shard3 hm1 hm2 hm3 h12 h23 hallow h
  | 4 => exact checkOrderedShard_spec checkOrdered_shard4 hm1 hm2 hm3 h12 h23 hallow h
  | 5 => exact checkOrderedShard_spec checkOrdered_shard5 hm1 hm2 hm3 h12 h23 hallow h
  | _ + 6 => omega

def family : Edges State State (Fin 15) :=
  fun i j => (words 15 (edge i j)).image (natToFinset 15)

theorem family_card (i j : State) : (family i j).card = M i j := by
  have hwf : wf 15 (edge i j) = true := safe_wf 15 (edge i j) (clean_edges i j)
  have inj : Set.InjOn (natToFinset 15) (↑(words 15 (edge i j)) : Set ℕ) := by
    intro x hx y hy h
    exact natToFinset_inj (words_lt 15 _ hx) (words_lt 15 _ hy) h
  rw [family, Finset.card_image_iff.mpr inj, card_words 15 _ hwf, sizes_eq i j]

theorem mem_words_M_ne_zero {i a : State} {w : ℕ} (hw : w ∈ words 15 (edge i a)) : M i a ≠ 0 := by
  have hwf : wf 15 (edge i a) = true := safe_wf 15 (edge i a) (clean_edges i a)
  have hpos : 0 < (words 15 (edge i a)).card := Finset.card_pos.mpr ⟨w, hw⟩
  rw [card_words 15 _ hwf, sizes_eq i a] at hpos
  omega

theorem layer_ordered {i j k a b c : State}
    (h12 : eIdx i a ≤ eIdx j b) (h23 : eIdx j b ≤ eIdx k c)
    (hallow : allowed i j k)
    {u v w : ℕ} (hu : u ∈ words 15 (edge i a)) (hv : v ∈ words 15 (edge j b))
    (hw : w ∈ words 15 (edge k c)) (hc : Compat u v w) :
    allowed a b c ∧ (a = b → b = c → i = j ∧ j = k ∧ u = v ∧ v = w) := by
  have hm1 : M i a ≠ 0 := mem_words_M_ne_zero hu
  have hm2 : M j b ≠ 0 := mem_words_M_ne_zero hv
  have hm3 : M k c ≠ 0 := mem_words_M_ne_zero hw
  have hchk := checkOrdered_spec hm1 hm2 hm3 h12 h23 hallow
  unfold checkOne at hchk
  have haB : allowedB i j k = true := hallow
  rw [haB] at hchk
  simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true] at hchk
  rcases hchk with ⟨habc, hback⟩ | hav
  · refine ⟨habc, fun hab hbc => ?_⟩
    subst hbc hab
    simp only [beq_self_eq_true, Bool.and_self, Bool.not_true, beq_iff_eq, Bool.false_eq_true,
               false_or] at hback
    rcases hback with ⟨hij, hjk⟩
    subst hij hjk
    obtain ⟨rfl, rfl⟩ := safe_sound 15 (edge i a) (clean_edges i a) hu hv hw hc
    exact ⟨rfl, rfl, rfl, rfl⟩
  · exact (avoid_sound 15 _ _ _ hav hu hv hw hc).elim

theorem layer_all : Layer allowed allowed family := by
  intro i j k hallow a b c x hx y hy z hz he
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
  have hc : Compat u v w :=
    compat_of_interEq (words_lt 15 _ hu) (words_lt 15 _ hv) (words_lt 15 _ hw) he
  by_cases h12 : eIdx i a ≤ eIdx j b
  · by_cases h23 : eIdx j b ≤ eIdx k c
    · obtain ⟨h1, h2⟩ := layer_ordered h12 h23 hallow hu hv hw hc
      refine ⟨h1, fun hab hbc => ?_⟩
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h2 hab hbc
      exact ⟨rfl, rfl, rfl, rfl⟩
    · have h32 : eIdx k c ≤ eIdx j b := Nat.le_of_not_le h23
      by_cases h13 : eIdx i a ≤ eIdx k c
      · obtain ⟨h1, h2⟩ := layer_ordered h13 h32 (allowed_symm_23 _ _ _ hallow) hu hw hv (compat_symm_23 hc)
        refine ⟨allowed_symm_23 _ _ _ h1, fun hab hbc => ?_⟩
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h2 (hab.trans hbc) hbc.symm
        exact ⟨rfl, rfl, rfl, rfl⟩
      · have h31 : eIdx k c ≤ eIdx i a := Nat.le_of_not_le h13
        obtain ⟨h1, h2⟩ := layer_ordered h31 h12 (allowed_symm_12 _ _ _ (allowed_symm_23 _ _ _ hallow)) hw hu hv (compat_symm_12 (compat_symm_23 hc))
        refine ⟨allowed_symm_23 _ _ _ (allowed_symm_12 _ _ _ h1), fun hab hbc => ?_⟩
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h2 (hab.trans hbc).symm hab
        exact ⟨rfl, rfl, rfl, rfl⟩
  · have h21 : eIdx j b ≤ eIdx i a := Nat.le_of_not_le h12
    by_cases h13 : eIdx i a ≤ eIdx k c
    · obtain ⟨h1, h2⟩ := layer_ordered h21 h13 (allowed_symm_12 _ _ _ hallow) hv hu hw (compat_symm_12 hc)
      refine ⟨allowed_symm_12 _ _ _ h1, fun hab hbc => ?_⟩
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h2 hab.symm (hab.trans hbc)
      exact ⟨rfl, rfl, rfl, rfl⟩
    · have h31 : eIdx k c ≤ eIdx i a := Nat.le_of_not_le h13
      by_cases h23 : eIdx j b ≤ eIdx k c
      · obtain ⟨h1, h2⟩ := layer_ordered h23 h31 (allowed_symm_23 _ _ _ (allowed_symm_12 _ _ _ hallow)) hv hw hu (compat_symm_23 (compat_symm_12 hc))
        refine ⟨allowed_symm_12 _ _ _ (allowed_symm_23 _ _ _ h1), fun hab hbc => ?_⟩
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h2 hbc (hab.trans hbc).symm
        exact ⟨rfl, rfl, rfl, rfl⟩
      · have h32 : eIdx k c ≤ eIdx j b := Nat.le_of_not_le h23
        obtain ⟨h1, h2⟩ := layer_ordered h32 h21 (allowed_symm_12 _ _ _ (allowed_symm_23 _ _ _ (allowed_symm_12 _ _ _ hallow))) hw hv hu (compat_symm_13 hc)
        refine ⟨allowed_symm_12 _ _ _ (allowed_symm_23 _ _ _ (allowed_symm_12 _ _ _ h1)), fun hab hbc => ?_⟩
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h2 hbc.symm hab.symm
        exact ⟨rfl, rfl, rfl, rfl⟩

def firstBit : Edges Unit State Unit :=
  fun _ i => if i.val = 0 then {∅} else if i.val = 1 then {{()}} else ∅

def lastBit : Fam State Unit :=
  fun i => if i.val = 0 then {{()}} else if i.val = 1 then {∅} else ∅

theorem first_ok : Layer (fun (_ _ _ : Unit) => True) allowed firstBit := by
  intro i j k _ a b c x hx y hy z hz h
  have hc' (d : State) (w : Finset Unit) (g : w ∈ firstBit () d) :
      (d = ⟨0, by omega⟩ ∧ w = ∅) ∨ (d = ⟨1, by omega⟩ ∧ w = {()}) := by
    fin_cases d <;> simp_all [firstBit]
  rcases hc' a x hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hc' b y hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hc' c z hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [IsInterEq] at h <;> simp <;> unfold allowed allowedB allowedMask <;> decide +kernel

theorem last_ok : Strong allowed lastBit := by
  intro i j k r x hx y hy z hz h
  have hc' (d : State) (w : Finset Unit) (g : w ∈ lastBit d) :
      (d = ⟨0, by omega⟩ ∧ w = {()}) ∨ (d = ⟨1, by omega⟩ ∧ w = ∅) := by
    fin_cases d <;> simp_all [lastBit]
  rcases hc' i x hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hc' j y hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hc' k z hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [IsInterEq] at h <;> revert r <;> unfold allowed allowedB allowedMask <;> decide +kernel

theorem walk_count_le (n : ℕ) :
    count M finish n ⟨0, by omega⟩ + count M finish n ⟨1, by omega⟩ ≤
      maxSunflowerFree (15 * n + 2) := by
  obtain ⟨T, t, te, G, ct, g, hc⟩ := walks allowed_diag layer_all last_ok n
  have sf : IsStrongSF (prepend firstBit G ()) := by
    intro x hx y hy z hz he
    exact (prepend_strong first_ok g (i := ()) (j := ()) (k := ()) trivial x hx y hy z hz he).2.2
  have eq : Fintype.card (Unit ⊕ T) = 15 * n + 2 := by
    rw [Fintype.card_sum, ct, Fintype.card_unit, Fintype.card_fin, Nat.mul_comm]
    omega
  have bound := card_le_maxSunflowerFree_of_equiv eq sf
  have hlast : (fun j : State => (lastBit j).card) = finish := by
    funext j; fin_cases j <;> simp [lastBit, finish]
  have hsz : (fun i j : State => (family i j).card) = M := by
    funext i j; exact family_card i j
  simp only [hsz, hlast] at hc
  rw [prepend_card first_ok g (i := ()) trivial] at bound
  have hsum : ∑ j : State, (firstBit () j).card * (G j).card =
      count M finish n ⟨0, by omega⟩ + count M finish n ⟨1, by omega⟩ := by
    simp [Fin.sum_univ_succ, firstBit, hc]
  rwa [hsum] at bound

theorem perron_step_ok : ∀ i : State, P_num * subEig i ≤ Q_den * ∑ j : State, M i j * subEig j := by
  decide +kernel

theorem init_cover_ok : ∀ i : State, subEig i ≤ D_init * count M finish K0_init i := by
  decide +kernel

theorem rate_ineq_ok : bound_num ^ 15 * Q_den < P_num * bound_den ^ 15 := by
  decide +kernel

theorem c49a_sunflower_lower_bound :
    recordBound < sunflowerCapacity ∧
    ∀ᶠ n : ℕ in Filter.atTop, recordBound ^ n < (maxSunflowerFree n : ℝ) := by
  have hQ : 0 < Q_den := by decide +kernel
  have hD : 0 < D_init := by decide +kernel
  have hsub := count_subeig_lower M finish subEig P_num Q_den K0_init D_init hQ hD
    perron_step_ok init_cover_ok
  set ρ : ℝ := (P_num : ℝ) / (Q_den : ℝ)
  set C₁ : ℝ := ((subEig ⟨0, by omega⟩ : ℝ) + (subEig ⟨1, by omega⟩ : ℝ)) / (D_init : ℝ)
  have hρ_gt : 1 < ρ := by
    dsimp [ρ, P_num, Q_den]; norm_num
  have hC₁_pos : 0 < C₁ := by
    dsimp [C₁, subEig, D_init]; norm_num
  have hq_pos : 0 < recordBound := by
    unfold recordBound; norm_num
  have hq_lt : recordBound ^ (15 : ℕ) < ρ := by
    dsimp [ρ, recordBound]
    have hden_pos : (0 : ℝ) < (bound_den : ℝ) ^ 15 := by unfold bound_den; positivity
    have hQ_pos : (0 : ℝ) < (Q_den : ℝ) := Nat.cast_pos.mpr hQ
    have hineq : ((bound_num : ℝ) ^ 15) * (Q_den : ℝ) < (P_num : ℝ) * ((bound_den : ℝ) ^ 15) := by
      exact_mod_cast rate_ineq_ok
    have h1 : (bound_num : ℝ) / (bound_den : ℝ) = (1571642688886 : ℝ) / (10 ^ 12 : ℝ) := by
      unfold bound_num bound_den; norm_num
    rw [← h1, div_pow, div_lt_div_iff₀ hden_pos hQ_pos]
    exact hineq
  apply stride15_asymptotics (K0 := K0_init) hρ_gt hC₁_pos hq_pos hq_lt
  intro k
  have h0 := hsub k ⟨0, by omega⟩
  have h1 := hsub k ⟨1, by omega⟩
  have hwc : (count M finish (k + K0_init) ⟨0, by omega⟩ : ℝ) +
             (count M finish (k + K0_init) ⟨1, by omega⟩ : ℝ) ≤
             (maxSunflowerFree (15 * (k + K0_init) + 2) : ℝ) := by
    exact_mod_cast walk_count_le (k + K0_init)
  have hC : C₁ * ρ ^ k =
      ρ ^ k * ((subEig ⟨0, by omega⟩ : ℝ) / (D_init : ℝ)) +
      ρ ^ k * ((subEig ⟨1, by omega⟩ : ℝ) / (D_init : ℝ)) := by
    dsimp [C₁]; ring
  linarith

end C49aSunflower.Proof
