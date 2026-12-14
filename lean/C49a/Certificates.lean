module

public import C49a.PairMatrix
public import C49a.CoreMasks
public import C49a.Extras

/-!
# Finite certificates for the extra sets

Write a set of the block as `(c, u, v)`: a six-bit core and two ten-bit pendant traces.
The pure gluing part consists of the sets `(x >>> 2, m₁ >>> 1, m₂ >>> 1)` with `x` in `XList`
and `m₁`, `m₂` in `HList`, where bit `0` of `m₁` is the complement of bit `0` of `x` and
bit `0` of `m₂` is the complement of bit `1` of `x`. The extra sets are listed in
`C49a.Extras`.

A triple with equal pairwise intersections contains zero, one, two or three extra sets.
The first case is the gluing lemma. The other three are settled by the Boolean checks
below, which the kernel evaluates:

* `eeeCheck`: for each extra set `A`, the only pair `(B, C)` of extra sets such that
  `A, B, C` have equal pairwise intersections is `(A, A)`.
* `eemCheck`: no pair of extra sets has equal pairwise intersections with a set of the
  pure gluing part.
* `emmCheck`: no extra set has equal pairwise intersections with two sets of the pure
  gluing part.

Nothing in this file depends on the particular list of extra sets.
-/

@[expose] public section

namespace C49aSunflower.Certificates

open C49aSunflower.PairMatrix C49aSunflower.CoreMasks C49aSunflower.Extras

/-- A set of the block as `(core, first trace, second trace)`. -/
abbrev Tr := Nat × Nat × Nat

/-- The extra sets as one list. -/
noncomputable def extras : List Tr := flatF extraChunks

/-- Number of extra sets; also the row length of the pair matrices. -/
noncomputable def EN : Nat := lenF extras

/-- Core bit `k`. -/
def accC (k : Nat) (t : Tr) : Bool := bitB t.1 k

/-- Bit `k` of the first trace. -/
def accU (k : Nat) (t : Tr) : Bool := bitB t.2.1 k

/-- Bit `k` of the second trace. -/
def accV (k : Nat) (t : Tr) : Bool := bitB t.2.2 k

/-- Pairs of extra sets whose cores have equal pairwise intersections with `c`. -/
noncomputable def TC (c : Nat) : Nat := tAnd EN accC extraChunks c 6

/-- Pairs of extra sets whose first traces have equal pairwise intersections with `u`. -/
noncomputable def TU (u : Nat) : Nat := tAnd EN accU extraChunks u 10

/-- Pairs of extra sets whose second traces have equal pairwise intersections with `v`. -/
noncomputable def TV (v : Nat) : Nat := tAnd EN accV extraChunks v 10

/-- Pairs of extra sets that have equal pairwise intersections with `(c, u, v)`. -/
noncomputable def tOf : Tr → Nat
  | (c, u, v) => Nat.land (Nat.land (TC c) (TU u)) (TV v)

/-! ### Three extra sets -/

noncomputable def eeeGo (ws : List Tr) : Nat → Bool :=
  @List.rec Tr (fun _ => Nat → Bool) (fun _ => true)
    (fun t _ ih i =>
      Nat.beq (tOf t) (Nat.shiftLeft 1 (Nat.add (Nat.mul i EN) i)) && ih (Nat.succ i)) ws

noncomputable def eeeCheck : Bool := eeeGo extras 0

/-! ### Two extra sets and one set of the pure gluing part -/

/-- Union of `T (m >>> 1)` over the members `m` of `ms` whose bit `0` differs from `b`. -/
noncomputable def orH (T : Nat → Nat) (b : Bool) (ms : List Nat) : Nat :=
  @List.rec Nat (fun _ => Nat) 0
    (fun m _ ih => cond (Bool.xor (bitB m 0) b) (Nat.lor (T (Nat.shiftRight m 1)) ih) ih) ms

noncomputable def eemCheck : Bool :=
  allF (fun x => Nat.beq
    (Nat.land (Nat.land (TC (Nat.shiftRight x 2)) (orH TU (bitB x 0) HList))
      (orH TV (bitB x 1) HList)) 0) XList

/-! ### One extra set and two sets of the pure gluing part -/

/-- Row length of the pair matrices over `HList`. -/
noncomputable def HN : Nat := lenF HList

/-- Bit `k` of the trace `m >>> 1`. -/
def accH (k : Nat) (m : Nat) : Bool := bitB m (Nat.succ k)

/-- Pairs of members of `HList` whose traces have equal pairwise intersections with `u`. -/
noncomputable def TH (u : Nat) : Nat := tAnd HN accH [HList] u 10

/-- Pairs `(m, m')` of members of `HList` with bit `0` of `m` different from `b₂` and bit `0`
of `m'` different from `b₃`. -/
noncomputable def blockH (b₂ b₃ : Bool) : Nat :=
  rowsFC HN (fun m : Nat =>
    cond (Bool.xor (bitB m 0) b₂) (colB (fun m : Nat => Bool.xor (bitB m 0) b₃) [HList]) 0)
    [HList]

/-- Whether `u` has equal pairwise intersections with the traces of two members of `HList`
of the classes given by `b₂`, `b₃`. -/
noncomputable def wH (u : Nat) (b₂ b₃ : Bool) : Bool :=
  !(Nat.beq (Nat.land (TH u) (blockH b₂ b₃)) 0)

/-- `flowerMask` by primitive operations. -/
def fmB (a b c : Nat) : Bool :=
  Nat.beq (Nat.land a b) (Nat.land a c) && Nat.beq (Nat.land a b) (Nat.land b c)

noncomputable def emmOne : Tr → Bool
  | (c, u, v) => Nat.beq u 0 || (Nat.beq v 0 ||
      allF (fun x₂ => allF (fun x₃ =>
        !(fmB c (Nat.shiftRight x₂ 2) (Nat.shiftRight x₃ 2)) ||
        !(wH u (bitB x₂ 0) (bitB x₃ 0) && wH v (bitB x₂ 1) (bitB x₃ 1))) XList) XList)

noncomputable def emmCheck : Bool := allF emmOne extras

/-! ### Ranges and counts -/

noncomputable def boundsCheck : Bool :=
  allF (fun t : Tr => match t with
    | (c, u, v) =>
      Nat.ble (Nat.succ c) 64 && (Nat.ble (Nat.succ u) 1024 && Nat.ble (Nat.succ v) 1024))
    extras

/-- Whether the core of `t` has port bits `(p, q)`. -/
def portB (p q : Bool) (t : Tr) : Bool :=
  !(Bool.xor (bitB t.1 0) p) && !(Bool.xor (bitB t.1 1) q)

/-- Number of extra sets with port bits `(p, q)`. -/
noncomputable def extraPort (p q : Bool) : Nat := countF (portB p q) extras

/-! ### Kernel evaluation -/

theorem cert_bounds : boundsCheck = true := by decide +kernel
theorem cert_eee : eeeCheck = true := by decide +kernel
theorem cert_eem : eemCheck = true := by decide +kernel
theorem cert_emm : emmCheck = true := by decide +kernel
theorem cert_extraPort_00 : extraPort false false = extraN00 := by decide +kernel
theorem cert_extraPort_01 : extraPort false true = extraN01 := by decide +kernel
theorem cert_extraPort_10 : extraPort true false = extraN10 := by decide +kernel
theorem cert_extraPort_11 : extraPort true true = extraN11 := by decide +kernel

end C49aSunflower.Certificates
