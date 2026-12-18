module

public import C49a.Data

@[expose] public section

namespace C49aSunflower.Proof

open C49aSunflower.Trie15 C49aSunflower.Data

def eIdx (i a : State) : ℕ := i.val * 10 + a.val

def checkOne (i j k a b c : State) : Bool :=
  !allowedB i j k ||
  (allowedB a b c && (!(a == b && b == c) || (i == j && j == k))) ||
  avoid 15 (edge i a) (edge j b) (edge k c)

def checkOrderedShard (s : ℕ) : Bool :=
  (List.finRange 10).all fun i =>
  (List.finRange 10).all fun a =>
  if M i a == 0 then true else
  (List.finRange 10).all fun j =>
  (List.finRange 10).all fun b =>
  if M j b == 0 || eIdx j b < eIdx i a then true else
  (List.finRange 10).all fun k =>
  if !allowedB i j k then true else
  (List.finRange 10).all fun c =>
  if M k c == 0 || eIdx k c < eIdx j b then true else
  if (eIdx i a + eIdx j b + 2 * eIdx k c) % 6 != s then true else
  checkOne i j k a b c

theorem checkOrderedShard_spec {s : ℕ} (h : checkOrderedShard s = true)
    {i j k a b c : State}
    (hm1 : M i a ≠ 0) (hm2 : M j b ≠ 0) (hm3 : M k c ≠ 0)
    (h12 : eIdx i a ≤ eIdx j b) (h23 : eIdx j b ≤ eIdx k c)
    (hallow : allowed i j k)
    (hs : (eIdx i a + eIdx j b + 2 * eIdx k c) % 6 = s) :
    checkOne i j k a b c = true := by
  unfold checkOrderedShard at h
  rw [List.all_eq_true] at h
  have hi := h i (List.mem_finRange i)
  rw [List.all_eq_true] at hi
  have ha := hi a (List.mem_finRange a)
  have hma : (M i a == 0) = false := beq_false_of_ne hm1
  rw [hma] at ha
  simp only [Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at ha
  have hj := ha j (List.mem_finRange j)
  have hb := hj b (List.mem_finRange b)
  have hmb : (M j b == 0 || decide (eIdx j b < eIdx i a)) = false := by
    simp [beq_false_of_ne hm2, Nat.not_lt.mpr h12]
  rw [hmb] at hb
  simp only [Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at hb
  have hk := hb k (List.mem_finRange k)
  have haB : (!allowedB i j k) = false := by
    have : allowedB i j k = true := hallow
    simp [this]
  rw [haB] at hk
  simp only [Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at hk
  have hc := hk c (List.mem_finRange c)
  have hmc : (M k c == 0 || decide (eIdx k c < eIdx j b)) = false := by
    simp [beq_false_of_ne hm3, Nat.not_lt.mpr h23]
  rw [hmc] at hc
  simp only [Bool.false_eq_true, ↓reduceIte] at hc
  have hms : ((eIdx i a + eIdx j b + 2 * eIdx k c) % 6 != s) = false := by
    simp [hs]
  rw [hms] at hc
  simpa using hc

end C49aSunflower.Proof
