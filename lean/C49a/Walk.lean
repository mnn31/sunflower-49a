module

public import C49a.Gluing

/-!
# Edge-labelled walks on a finite state graph

This generalises the two-port chain of `C49a.Gluing` (two states, one block per step) to any finite
set of states `σ` and edge labels `ι`. Each label `a` goes from `src a` to `dst a` and carries a
family of words `words a` on a ground type `β`. A walk of length `k` is a start state followed by
`k` steps `(a, x)` with `x ∈ words a`; it is encoded as the set

  `start s₀` (on `α₀`)  ∪  `x₁, …, x_k` on `k` disjoint copies of `β`  ∪  `stop s_k` (on `α₁`).

The opposite-port chain is the case `σ = {0, 1}`, `start s = {port}` iff `s = 1`,
`stop s = {port}` iff `s = 0`, with the four labels given by the port bits of the block.

Main results:
* `encFull_eq_of_interEq`: a local invariant `R` on ordered triples of states (closed under all
  steps whose three words have equal pairwise intersections, diagonal on steps into a constant
  triple, and constant on triples allowed by the start and end gadgets) makes every
  intersection-equal triple of encoded walks a triple of equal walks;
* `family_isStrongSF`, `card_family`: the encoded family is strongly `3`-sunflower-free and has
  exactly as many members as there are walks;
* `cnt_succ`: the number of walks ending in each state obeys the transfer recursion;
* `card_family_lower`: a Collatz-Wielandt vector `v > 0` with `λ v ≤ M v` gives
  `λ^k · (Σ_{s ∈ S0} v s) / V ≤ #(walks of length k+1 ending in S1)`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace C49aSunflower.Walk

open C49aSunflower.Gluing

/-- An edge-labelled walk model. -/
structure Model (σ ι β α₀ α₁ : Type*) where
  src : ι → σ
  dst : ι → σ
  words : ι → Finset (Finset β)
  start : σ → Finset α₀
  stop : σ → Finset α₁
  S0 : Finset σ
  S1 : Finset σ

variable {σ ι β α₀ α₁ : Type*} [DecidableEq σ] [DecidableEq ι] [DecidableEq β]
  [DecidableEq α₀] [DecidableEq α₁]

/-- Steps are stored most recent first. -/
abbrev Steps (ι β : Type*) := List (ι × Finset β)

/-- Current state of a walk with start state `s`. -/
def curL (D : Model σ ι β α₀ α₁) (s : σ) : Steps ι β → σ
  | [] => s
  | p :: _ => D.dst p.1

/-- Validity of a walk. -/
def Valid (D : Model σ ι β α₀ α₁) (s : σ) : Steps ι β → Prop
  | [] => s ∈ D.S0
  | p :: rest => Valid D s rest ∧ D.src p.1 = curL D s rest ∧ p.2 ∈ D.words p.1

/-- Position `n` copy of `β` inside `α₀ ⊕ (ℕ × β)`. -/
def slotEmb (n : ℕ) : β ↪ α₀ ⊕ (ℕ × β) :=
  ⟨fun b => Sum.inr (n, b), by intro a b h; simpa using h⟩

/-- Encoding without the end gadget. -/
def encP (D : Model σ ι β α₀ α₁) (s : σ) : Steps ι β → Finset (α₀ ⊕ (ℕ × β))
  | [] => (D.start s).map Function.Embedding.inl
  | p :: rest => encP D s rest ∪ p.2.map (slotEmb rest.length)

/-- Elements living strictly below position `n` (or in the start gadget). -/
def Low (n : ℕ) : α₀ ⊕ (ℕ × β) → Prop
  | Sum.inl _ => True
  | Sum.inr q => q.1 < n

instance (n : ℕ) : DecidablePred (Low (α₀ := α₀) (β := β) n) := fun x => by
  cases x with
  | inl a => exact isTrue trivial
  | inr q => exact (inferInstance : Decidable (q.1 < n))

theorem encP_low (D : Model σ ι β α₀ α₁) (s : σ) :
    ∀ (l : Steps ι β), ∀ x ∈ encP D s l, Low l.length x
  | [], x, hx => by
      simp only [encP, Finset.mem_map] at hx
      obtain ⟨a, _, rfl⟩ := hx
      trivial
  | p :: rest, x, hx => by
      simp only [encP, Finset.mem_union, Finset.mem_map] at hx
      rcases hx with hx | ⟨b, _, rfl⟩
      · have := encP_low D s rest x hx
        cases x with
        | inl a => trivial
        | inr q => simp only [Low, List.length_cons] at this ⊢; omega
      · simp [slotEmb, Low]

theorem encP_filter_low (D : Model σ ι β α₀ α₁) (s : σ) (p : ι × Finset β) (rest : Steps ι β) :
    (encP D s (p :: rest)).filter (Low rest.length) = encP D s rest := by
  ext x
  simp only [encP, Finset.mem_filter, Finset.mem_union, Finset.mem_map]
  constructor
  · rintro ⟨hx | ⟨b, _, rfl⟩, hlow⟩
    · exact hx
    · simp [slotEmb, Low] at hlow
  · intro hx
    exact ⟨Or.inl hx, encP_low D s rest x hx⟩

theorem encP_filter_high (D : Model σ ι β α₀ α₁) (s : σ) (p : ι × Finset β) (rest : Steps ι β) :
    (encP D s (p :: rest)).filter (fun x => ¬ Low rest.length x) = p.2.map (slotEmb rest.length) := by
  ext x
  simp only [encP, Finset.mem_filter, Finset.mem_union, Finset.mem_map]
  constructor
  · rintro ⟨hx | hx, hlow⟩
    · exact absurd (encP_low D s rest x hx) hlow
    · exact hx
  · rintro ⟨b, hb, rfl⟩
    exact ⟨Or.inr ⟨b, hb, rfl⟩, by simp [slotEmb, Low]⟩

/-! ### Intersection-equality under filters and embeddings -/

theorem isInterEq_filter {γ : Type*} [DecidableEq γ] {A B C : Finset γ} (q : γ → Prop)
    [DecidablePred q] (h : IsInterEq A B C) :
    IsInterEq (A.filter q) (B.filter q) (C.filter q) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_⟩
  · rw [← Finset.filter_inter_distrib, ← Finset.filter_inter_distrib, h1]
  · rw [← Finset.filter_inter_distrib, ← Finset.filter_inter_distrib, h2]

theorem isInterEq_of_map {γ δ : Type*} [DecidableEq γ] [DecidableEq δ] (f : γ ↪ δ)
    {A B C : Finset γ} (h : IsInterEq (A.map f) (B.map f) (C.map f)) : IsInterEq A B C := by
  obtain ⟨h1, h2⟩ := h
  rw [← Finset.map_inter, ← Finset.map_inter] at h1 h2
  exact ⟨Finset.map_injective f h1, Finset.map_injective f h2⟩

/-! ### The local-to-global invariant -/

section Invariant

variable (D : Model σ ι β α₀ α₁) (R : σ → σ → σ → Prop)

/-- Start condition: every start triple allowed by the start gadget is in `R`. -/
def StartOK : Prop :=
  ∀ s₁ ∈ D.S0, ∀ s₂ ∈ D.S0, ∀ s₃ ∈ D.S0,
    IsInterEq (D.start s₁) (D.start s₂) (D.start s₃) → R s₁ s₂ s₃

/-- Step condition: from a triple in `R`, every step with intersection-equal words lands in `R`,
and a step into a constant triple uses one label and one word. -/
def StepOK : Prop :=
  ∀ a b c : ι, R (D.src a) (D.src b) (D.src c) →
    ∀ x ∈ D.words a, ∀ y ∈ D.words b, ∀ z ∈ D.words c, IsInterEq x y z →
      R (D.dst a) (D.dst b) (D.dst c) ∧
        (D.dst a = D.dst b → D.dst b = D.dst c → a = b ∧ b = c ∧ x = y ∧ y = z)

/-- End condition: a triple in `R` of end states allowed by the end gadget is constant. -/
def StopOK : Prop :=
  ∀ t₁ t₂ t₃ : σ, R t₁ t₂ t₃ → t₁ ∈ D.S1 → t₂ ∈ D.S1 → t₃ ∈ D.S1 →
    IsInterEq (D.stop t₁) (D.stop t₂) (D.stop t₃) → t₁ = t₂ ∧ t₂ = t₃

variable {D R}

theorem encP_triple (hS : StartOK D R) (hT : StepOK D R) :
    ∀ (l₁ l₂ l₃ : Steps ι β) (s₁ s₂ s₃ : σ), l₁.length = l₂.length → l₂.length = l₃.length →
      Valid D s₁ l₁ → Valid D s₂ l₂ → Valid D s₃ l₃ →
      IsInterEq (encP D s₁ l₁) (encP D s₂ l₂) (encP D s₃ l₃) →
      R (curL D s₁ l₁) (curL D s₂ l₂) (curL D s₃ l₃) ∧
        (curL D s₁ l₁ = curL D s₂ l₂ → curL D s₂ l₂ = curL D s₃ l₃ →
          s₁ = s₂ ∧ s₂ = s₃ ∧ l₁ = l₂ ∧ l₂ = l₃)
  | [], l₂, l₃, s₁, s₂, s₃, h12, h23, v₁, v₂, v₃, hI => by
      have e2 : l₂ = [] := List.eq_nil_of_length_eq_zero (by simpa using h12.symm)
      have e3 : l₃ = [] := List.eq_nil_of_length_eq_zero (by rw [← h23, ← h12]; rfl)
      subst e2 e3
      simp only [encP] at hI
      have hI' := isInterEq_of_map _ hI
      refine ⟨hS s₁ v₁ s₂ v₂ s₃ v₃ hI', ?_⟩
      intro h1 h2
      exact ⟨h1, h2, rfl, rfl⟩
  | p₁ :: r₁, l₂, l₃, s₁, s₂, s₃, h12, h23, v₁, v₂, v₃, hI => by
      obtain ⟨p₂, r₂, rfl⟩ : ∃ p₂ r₂, l₂ = p₂ :: r₂ := by
        cases l₂ with
        | nil => simp at h12
        | cons p r => exact ⟨p, r, rfl⟩
      obtain ⟨p₃, r₃, rfl⟩ : ∃ p₃ r₃, l₃ = p₃ :: r₃ := by
        cases l₃ with
        | nil => simp at h23
        | cons p r => exact ⟨p, r, rfl⟩
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h12 h23
      obtain ⟨v₁, hs₁, hw₁⟩ := v₁
      obtain ⟨v₂, hs₂, hw₂⟩ := v₂
      obtain ⟨v₃, hs₃, hw₃⟩ := v₃
      -- low part
      have hlow := isInterEq_filter (Low r₁.length) hI
      rw [encP_filter_low, h12, encP_filter_low, h23, encP_filter_low] at hlow
      -- high part
      have hhigh := isInterEq_filter (fun x => ¬ Low r₁.length x) hI
      rw [encP_filter_high, h12, encP_filter_high, h23, encP_filter_high] at hhigh
      have hW := isInterEq_of_map _ hhigh
      obtain ⟨hR, hc⟩ := encP_triple hS hT r₁ r₂ r₃ s₁ s₂ s₃ h12 h23 v₁ v₂ v₃ hlow
      rw [← hs₁, ← hs₂, ← hs₃] at hR
      obtain ⟨hR', hdiag⟩ := hT p₁.1 p₂.1 p₃.1 hR p₁.2 hw₁ p₂.2 hw₂ p₃.2 hw₃ hW
      refine ⟨hR', ?_⟩
      intro e12 e23
      obtain ⟨la, lb, xa, xb⟩ := hdiag e12 e23
      have c12 : curL D s₁ r₁ = curL D s₂ r₂ := by rw [← hs₁, ← hs₂, la]
      have c23 : curL D s₂ r₂ = curL D s₃ r₃ := by rw [← hs₂, ← hs₃, lb]
      obtain ⟨es12, es23, er12, er23⟩ := hc c12 c23
      refine ⟨es12, es23, ?_, ?_⟩
      · rw [er12, Prod.ext la xa]
      · rw [er23, Prod.ext lb xb]

/-- Full encoding: the walk, then the end gadget of its current state. -/
def encFull (D : Model σ ι β α₀ α₁) (s : σ) (l : Steps ι β) : Finset ((α₀ ⊕ (ℕ × β)) ⊕ α₁) :=
  (encP D s l).map Function.Embedding.inl ∪ (D.stop (curL D s l)).map Function.Embedding.inr

theorem encFull_filter_left (s : σ) (l : Steps ι β) :
    (encFull D s l).filter (fun x => x.isLeft) = (encP D s l).map Function.Embedding.inl := by
  ext x; cases x <;> simp [encFull]

theorem encFull_filter_right (s : σ) (l : Steps ι β) :
    (encFull D s l).filter (fun x => ¬ x.isLeft) =
      (D.stop (curL D s l)).map Function.Embedding.inr := by
  ext x; cases x <;> simp [encFull]

/-- Main theorem: intersection-equal triples of encoded walks of equal length are constant. -/
theorem encFull_eq_of_interEq (hS : StartOK D R) (hT : StepOK D R) (hE : StopOK D R)
    {l₁ l₂ l₃ : Steps ι β} {s₁ s₂ s₃ : σ} (h12 : l₁.length = l₂.length)
    (h23 : l₂.length = l₃.length) (v₁ : Valid D s₁ l₁) (v₂ : Valid D s₂ l₂)
    (v₃ : Valid D s₃ l₃) (e₁ : curL D s₁ l₁ ∈ D.S1) (e₂ : curL D s₂ l₂ ∈ D.S1)
    (e₃ : curL D s₃ l₃ ∈ D.S1)
    (hI : IsInterEq (encFull D s₁ l₁) (encFull D s₂ l₂) (encFull D s₃ l₃)) :
    s₁ = s₂ ∧ s₂ = s₃ ∧ l₁ = l₂ ∧ l₂ = l₃ := by
  have hL := isInterEq_filter (fun x => x.isLeft) hI
  simp only [encFull_filter_left] at hL
  have hR := isInterEq_filter (fun x => ¬ x.isLeft) hI
  simp only [encFull_filter_right] at hR
  obtain ⟨hRin, hc⟩ := encP_triple hS hT l₁ l₂ l₃ s₁ s₂ s₃ h12 h23 v₁ v₂ v₃
    (isInterEq_of_map _ hL)
  obtain ⟨c12, c23⟩ := hE _ _ _ hRin e₁ e₂ e₃ (isInterEq_of_map _ hR)
  exact hc c12 c23

end Invariant

/-! ### The finite set of walks and the family -/

section Family

variable [Fintype ι] (D : Model σ ι β α₀ α₁)

/-- All valid walks of length `k`. -/
def walks : ℕ → Finset (σ × Steps ι β)
  | 0 => D.S0.image (fun s => (s, []))
  | k + 1 => (walks k).biUnion (fun w =>
      (Finset.univ.filter (fun a => D.src a = curL D w.1 w.2)).biUnion (fun a =>
        (D.words a).image (fun x => (w.1, (a, x) :: w.2))))

theorem mem_walks : ∀ (k : ℕ) (w : σ × Steps ι β),
    w ∈ walks D k ↔ Valid D w.1 w.2 ∧ w.2.length = k
  | 0, ⟨s, l⟩ => by
      cases l with
      | nil => simp [walks, Valid]
      | cons p r => simp [walks]
  | k + 1, ⟨s, l⟩ => by
      cases l with
      | nil => simp [walks]
      | cons p r =>
          simp only [walks, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_image, Prod.mk.injEq, List.cons.injEq, Valid, List.length_cons,
            Nat.add_right_cancel_iff]
          constructor
          · rintro ⟨⟨s', r'⟩, hw, a, ha, x, hx, rfl, rfl, rfl⟩
            obtain ⟨hv, hl⟩ := (mem_walks k _).1 hw
            exact ⟨⟨hv, ha, hx⟩, hl⟩
          · rintro ⟨⟨hv, ha, hx⟩, hl⟩
            refine ⟨⟨s, r⟩, (mem_walks k _).2 ⟨hv, hl⟩, p.1, ha, p.2, hx, rfl, ?_⟩
            exact ⟨rfl, rfl⟩

/-- Walks of length `k` ending in `S1`. -/
def endWalks (k : ℕ) : Finset (σ × Steps ι β) :=
  (walks D k).filter (fun w => curL D w.1 w.2 ∈ D.S1)

/-- The encoded family of walks of length `k`. -/
def family (k : ℕ) : Finset (Finset ((α₀ ⊕ (ℕ × β)) ⊕ α₁)) :=
  (endWalks D k).image (fun w => encFull D w.1 w.2)

variable {D} {R : σ → σ → σ → Prop}

theorem family_isStrongSF (hS : StartOK D R) (hT : StepOK D R) (hE : StopOK D R) (k : ℕ) :
    IsStrongSF (family D k) := by
  intro A hA B hB C hC hI
  simp only [family, endWalks, Finset.mem_image, Finset.mem_filter] at hA hB hC
  obtain ⟨⟨s₁, l₁⟩, ⟨hw₁, he₁⟩, rfl⟩ := hA
  obtain ⟨⟨s₂, l₂⟩, ⟨hw₂, he₂⟩, rfl⟩ := hB
  obtain ⟨⟨s₃, l₃⟩, ⟨hw₃, he₃⟩, rfl⟩ := hC
  obtain ⟨v₁, len₁⟩ := (mem_walks D k _).1 hw₁
  obtain ⟨v₂, len₂⟩ := (mem_walks D k _).1 hw₂
  obtain ⟨v₃, len₃⟩ := (mem_walks D k _).1 hw₃
  obtain ⟨rfl, rfl, rfl, rfl⟩ := encFull_eq_of_interEq hS hT hE
    (len₁.trans len₂.symm) (len₂.trans len₃.symm) v₁ v₂ v₃ he₁ he₂ he₃ hI
  exact ⟨rfl, rfl⟩

theorem card_family (hS : StartOK D R) (hT : StepOK D R) (hE : StopOK D R) (k : ℕ) :
    (family D k).card = (endWalks D k).card := by
  apply Finset.card_image_of_injOn
  intro w₁ hw₁ w₂ hw₂ heq
  simp only [endWalks, Finset.coe_filter, Set.mem_ofPred_eq] at hw₁ hw₂
  obtain ⟨v₁, len₁⟩ := (mem_walks D k _).1 hw₁.1
  obtain ⟨v₂, len₂⟩ := (mem_walks D k _).1 hw₂.1
  have hI : IsInterEq (encFull D w₁.1 w₁.2) (encFull D w₁.1 w₁.2) (encFull D w₂.1 w₂.2) := by
    simp only at heq
    refine ⟨?_, ?_⟩ <;> rw [heq]
  obtain ⟨-, e, -, f⟩ := encFull_eq_of_interEq hS hT hE rfl (len₁.trans len₂.symm) v₁ v₁ v₂
    hw₁.2 hw₁.2 hw₂.2 hI
  exact Prod.ext e f

end Family

/-! ### Counting walks: the transfer recursion -/

section Count

variable [Fintype ι] (D : Model σ ι β α₀ α₁)

/-- Number of walks of length `k` ending in state `t`. -/
def cnt (k : ℕ) (t : σ) : ℕ := ((walks D k).filter (fun w => curL D w.1 w.2 = t)).card

theorem cnt_zero [Fintype σ] (t : σ) : cnt D 0 t = if t ∈ D.S0 then 1 else 0 := by
  unfold cnt walks
  split_ifs with ht
  · rw [Finset.card_eq_one]
    refine ⟨(t, []), ?_⟩
    ext ⟨s, l⟩
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨s', hs', rfl, rfl⟩, h⟩
      exact ⟨h, rfl⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨⟨s, ht, rfl, rfl⟩, rfl⟩
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    rintro ⟨s, l⟩ h
    simp only [Finset.mem_filter, Finset.mem_image, Prod.mk.injEq] at h
    obtain ⟨⟨s', hs', rfl, rfl⟩, h⟩ := h
    exact ht (by simpa [curL] using h ▸ hs')

/-- The step map is injective. -/
theorem stepMap_injective :
    Function.Injective (fun q : ι × ((σ × Steps ι β) × Finset β) =>
      ((q.2.1.1, (q.1, q.2.2) :: q.2.1.2) : σ × Steps ι β)) := by
  rintro ⟨a, ⟨s, l⟩, x⟩ ⟨b, ⟨s', l'⟩, y⟩ h
  simp only [Prod.mk.injEq, List.cons.injEq] at h
  obtain ⟨rfl, ⟨rfl, rfl⟩, rfl⟩ := h
  rfl

theorem cnt_succ (k : ℕ) (t : σ) :
    cnt D (k + 1) t =
      ∑ a ∈ Finset.univ.filter (fun a => D.dst a = t), cnt D k (D.src a) * (D.words a).card := by
  have hset : (walks D (k + 1)).filter (fun w => curL D w.1 w.2 = t) =
      ((Finset.univ.filter (fun a => D.dst a = t)).sigma (fun a =>
        ((walks D k).filter (fun w => curL D w.1 w.2 = D.src a)) ×ˢ D.words a)).image
        (fun q => ((q.2.1.1, (q.1, q.2.2) :: q.2.1.2) : σ × Steps ι β)) := by
    ext ⟨s, l⟩
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_sigma, Finset.mem_univ, true_and,
      Finset.mem_product, Sigma.exists]
    constructor
    · rintro ⟨hw, hc⟩
      obtain ⟨hv, hl⟩ := (mem_walks D (k + 1) _).1 hw
      cases l with
      | nil => simp at hl
      | cons p r =>
          obtain ⟨hv', hs, hx⟩ := hv
          simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
          refine ⟨p.1, ⟨(s, r), p.2⟩, ⟨hc, ⟨(mem_walks D k _).2 ⟨hv', hl⟩, hs.symm⟩, hx⟩, rfl⟩
    · rintro ⟨a, ⟨⟨s', r⟩, x⟩, ⟨ha, ⟨hw, hc⟩, hx⟩, he⟩
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      obtain ⟨hv, hl⟩ := (mem_walks D k _).1 hw
      refine ⟨(mem_walks D (k + 1) _).2 ⟨⟨hv, hc.symm, hx⟩, by simp [hl]⟩, ha⟩
  unfold cnt
  rw [hset, Finset.card_image_of_injective]
  · rw [Finset.card_sigma]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.card_product]
  · intro q₁ q₂ h
    obtain ⟨a, w, x⟩ := q₁
    obtain ⟨b, w', y⟩ := q₂
    have := stepMap_injective (σ := σ) (ι := ι) (β := β) (a₁ := (a, (w, x))) (a₂ := (b, (w', y)))
      (by simpa using h)
    simp only [Prod.mk.injEq] at this
    obtain ⟨rfl, rfl, rfl⟩ := this
    rfl

/-- Walks ending in `S1` are counted by `cnt`. -/
theorem card_endWalks [Fintype σ] (k : ℕ) :
    (endWalks D k).card = ∑ t ∈ D.S1, cnt D k t := by
  unfold endWalks cnt
  rw [Finset.card_eq_sum_card_fiberwise (f := fun w => curL D w.1 w.2) (t := D.S1)]
  · refine Finset.sum_congr rfl (fun t ht => ?_)
    congr 1
    ext w
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2 ▸ ht⟩, h2⟩
  · intro w hw
    exact (Finset.mem_filter.1 hw).2

end Count

/-! ### Collatz-Wielandt growth -/

section Growth

variable [Fintype σ] [Fintype ι] (D : Model σ ι β α₀ α₁)

/-- `Σ_t cnt (k+1) t * v t = Σ_s cnt k s * (M v)_s`, with `(M v)_s` written over labels. -/
theorem sum_cnt_succ_mul (v : σ → ℝ) (k : ℕ) :
    ∑ t, (cnt D (k + 1) t : ℝ) * v t =
      ∑ s, (cnt D k s : ℝ) *
        ∑ a ∈ Finset.univ.filter (fun a => D.src a = s), ((D.words a).card : ℝ) * v (D.dst a) := by
  simp_rw [cnt_succ, Nat.cast_sum, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun a => Finset.univ.filter (fun t => D.dst a = t))]
  · rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun a => Finset.univ.filter (fun s => D.src a = s))]
    · refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_ite_eq, Finset.sum_ite_eq]
      simp only [Finset.mem_univ, ite_true, Nat.cast_mul]
      ring
    · intro a s; simp
  · intro t a; simp

variable {D}

/-- One Collatz-Wielandt step. -/
theorem cw_step {v : σ → ℝ} {lam : ℝ}
    (hcw : ∀ s, lam * v s ≤
      ∑ a ∈ Finset.univ.filter (fun a => D.src a = s), ((D.words a).card : ℝ) * v (D.dst a))
    (k : ℕ) :
    lam * ∑ s, (cnt D k s : ℝ) * v s ≤ ∑ t, (cnt D (k + 1) t : ℝ) * v t := by
  rw [sum_cnt_succ_mul, Finset.mul_sum]
  refine Finset.sum_le_sum (fun s _ => ?_)
  have hc : (0 : ℝ) ≤ cnt D k s := Nat.cast_nonneg _
  calc lam * ((cnt D k s : ℝ) * v s) = (cnt D k s : ℝ) * (lam * v s) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hcw s) hc

theorem cw_iter {v : σ → ℝ} {lam : ℝ} (hlam : 0 ≤ lam)
    (hcw : ∀ s, lam * v s ≤
      ∑ a ∈ Finset.univ.filter (fun a => D.src a = s), ((D.words a).card : ℝ) * v (D.dst a)) :
    ∀ k : ℕ, lam ^ k * ∑ s ∈ D.S0, v s ≤ ∑ t, (cnt D k t : ℝ) * v t
  | 0 => by
      simp only [pow_zero, one_mul, cnt_zero]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ D.S0)]
      rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
      have h2 : ∑ x ∈ Finset.univ.filter (fun x => x ∉ D.S0),
          ((if x ∈ D.S0 then 1 else 0 : ℕ) : ℝ) * v x = 0 := by
        refine Finset.sum_eq_zero (fun x hx => ?_)
        simp [(Finset.mem_filter.1 hx).2]
      rw [h2, add_zero]
      exact le_of_eq (Finset.sum_congr rfl (fun x hx => by simp [hx]))
  | k + 1 => by
      calc lam ^ (k + 1) * ∑ s ∈ D.S0, v s = lam * (lam ^ k * ∑ s ∈ D.S0, v s) := by ring
        _ ≤ lam * ∑ t, (cnt D k t : ℝ) * v t :=
            mul_le_mul_of_nonneg_left (cw_iter hlam hcw k) hlam
        _ ≤ _ := cw_step hcw k

/-- Lower bound on the number of walks of length `k + 1` ending in `S1`. Hypotheses: a vector
`0 ≤ v ≤ V` with `λ v ≤ M v`, and from every state some step reaches `S1` (`hret`). -/
theorem card_endWalks_lower {v : σ → ℝ} {lam V : ℝ} (hlam : 0 ≤ lam) (hV : 0 < V)
    (hvV : ∀ s, v s ≤ V)
    (hcw : ∀ s, lam * v s ≤
      ∑ a ∈ Finset.univ.filter (fun a => D.src a = s), ((D.words a).card : ℝ) * v (D.dst a))
    (hret : ∀ s, 1 ≤ ∑ a ∈ Finset.univ.filter (fun a => D.src a = s ∧ D.dst a ∈ D.S1),
      (D.words a).card)
    (k : ℕ) :
    lam ^ k * (∑ s ∈ D.S0, v s) / V ≤ ((endWalks D (k + 1)).card : ℝ) := by
  -- indicator of S1 as a vector
  set u : σ → ℝ := fun t => if t ∈ D.S1 then 1 else 0 with hu
  have hend : ((endWalks D (k + 1)).card : ℝ) = ∑ t, (cnt D (k + 1) t : ℝ) * u t := by
    rw [card_endWalks, Nat.cast_sum]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ D.S1)]
    rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
    have h2 : ∑ x ∈ Finset.univ.filter (fun x => x ∉ D.S1), (cnt D (k + 1) x : ℝ) * u x = 0 := by
      refine Finset.sum_eq_zero (fun x hx => ?_)
      simp [hu, (Finset.mem_filter.1 hx).2]
    rw [h2, add_zero]
    exact Finset.sum_congr rfl (fun x hx => by simp [hu, hx])
  have hMu : ∀ s, v s / V ≤
      ∑ a ∈ Finset.univ.filter (fun a => D.src a = s), ((D.words a).card : ℝ) * u (D.dst a) := by
    intro s
    have h1 : v s / V ≤ 1 := (div_le_one hV).2 (hvV s)
    refine le_trans h1 ?_
    have : (∑ a ∈ Finset.univ.filter (fun a => D.src a = s ∧ D.dst a ∈ D.S1),
        ((D.words a).card : ℝ)) =
        ∑ a ∈ Finset.univ.filter (fun a => D.src a = s), ((D.words a).card : ℝ) * u (D.dst a) := by
      rw [← Finset.filter_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      by_cases h : D.dst a ∈ D.S1 <;> simp [hu, h]
    rw [← this]
    exact_mod_cast hret s
  rw [hend, sum_cnt_succ_mul]
  have hiter := cw_iter hlam hcw k
  calc lam ^ k * (∑ s ∈ D.S0, v s) / V ≤ (∑ t, (cnt D k t : ℝ) * v t) / V :=
        div_le_div_of_nonneg_right hiter hV.le
    _ = ∑ s, (cnt D k s : ℝ) * (v s / V) := by
        rw [div_eq_mul_inv, Finset.sum_mul]; refine Finset.sum_congr rfl (fun s _ => by ring)
    _ ≤ _ := Finset.sum_le_sum (fun s _ =>
        mul_le_mul_of_nonneg_left (hMu s) (Nat.cast_nonneg _))

end Growth

/-! ### Passing to `maxSunflowerFree` -/

/-- A strongly `3`-sunflower-free family of subsets of a finite set `U` has at most
`maxSunflowerFree U.card` members. -/
theorem card_le_maxSunflowerFree_of_subset {γ : Type*} [DecidableEq γ] {U : Finset γ}
    {F : Finset (Finset γ)} (hU : ∀ A ∈ F, A ⊆ U) (hF : IsStrongSF F) :
    F.card ≤ maxSunflowerFree U.card := by
  classical
  let G : Finset (Finset U) := F.image (fun A => A.subtype (· ∈ U))
  have hback : ∀ A ∈ F, (A.subtype (· ∈ U)).map (Function.Embedding.subtype (· ∈ U)) = A :=
    fun A hA => Finset.subtype_map_of_mem (fun x hx => hU A hA hx)
  have hinj : Set.InjOn (fun A : Finset γ => A.subtype (· ∈ U)) F := by
    intro A hA B hB h
    rw [← hback A hA, ← hback B hB]
    simp only at h
    rw [h]
  have hG : IsStrongSF G := by
    intro A' hA' B' hB' C' hC' hI
    simp only [G, Finset.mem_image] at hA' hB' hC'
    obtain ⟨A, hA, rfl⟩ := hA'
    obtain ⟨B, hB, rfl⟩ := hB'
    obtain ⟨C, hC, rfl⟩ := hC'
    have hI' : IsInterEq A B C := by
      rw [← hback A hA, ← hback B hB, ← hback C hC]
      obtain ⟨h1, h2⟩ := hI
      refine ⟨?_, ?_⟩
      · rw [← Finset.map_inter, ← Finset.map_inter, h1]
      · rw [← Finset.map_inter, ← Finset.map_inter, h2]
    obtain ⟨rfl, rfl⟩ := hF A hA B hB C hC hI'
    exact ⟨rfl, rfl⟩
  have hcard : Fintype.card U = U.card := Fintype.card_coe U
  have := card_le_maxSunflowerFree_of_equiv hcard hG
  rwa [Finset.card_image_of_injOn hinj] at this

section Ground

variable [Fintype α₀] [Fintype α₁] [Fintype β] [Fintype ι] (D : Model σ ι β α₀ α₁)

/-- The ground set used by walks of length `k`. -/
def ground (k : ℕ) : Finset ((α₀ ⊕ (ℕ × β)) ⊕ α₁) :=
  ((Finset.univ : Finset α₀).disjSum ((Finset.range k) ×ˢ (Finset.univ : Finset β))).disjSum
    Finset.univ

theorem card_ground (k : ℕ) :
    (ground (β := β) (α₀ := α₀) (α₁ := α₁) k).card =
      Fintype.card α₀ + k * Fintype.card β + Fintype.card α₁ := by
  simp [ground, Finset.card_disjSum, Finset.card_product, Finset.card_range]

theorem family_subset_ground (k : ℕ) :
    ∀ A ∈ family D k, A ⊆ ground (β := β) (α₀ := α₀) (α₁ := α₁) k := by
  intro A hA x hx
  simp only [family, endWalks, Finset.mem_image, Finset.mem_filter] at hA
  obtain ⟨⟨s, l⟩, ⟨hw, _⟩, rfl⟩ := hA
  obtain ⟨_, hl⟩ := (mem_walks D k _).1 hw
  simp only [encFull, Finset.mem_union, Finset.mem_map] at hx
  rcases hx with ⟨y, hy, rfl⟩ | ⟨y, _, rfl⟩
  · have hlow := encP_low D s l y hy
    rw [hl] at hlow
    cases y with
    | inl a => simp [ground]
    | inr q => simp only [Low] at hlow; simp [ground, hlow]
  · simp [ground]

/-- The walk family of length `k` gives `f(|α₀| + k |β| + |α₁|) ≥ #walks`. -/
theorem endWalks_le_maxSunflowerFree {R : σ → σ → σ → Prop} (hS : StartOK D R) (hT : StepOK D R)
    (hE : StopOK D R) (k : ℕ) :
    (endWalks D k).card ≤
      maxSunflowerFree (Fintype.card α₀ + k * Fintype.card β + Fintype.card α₁) := by
  rw [← card_family hS hT hE, ← card_ground (β := β) (α₀ := α₀) (α₁ := α₁)]
  exact card_le_maxSunflowerFree_of_subset (family_subset_ground D k) (family_isStrongSF hS hT hE k)

end Ground

end C49aSunflower.Walk
