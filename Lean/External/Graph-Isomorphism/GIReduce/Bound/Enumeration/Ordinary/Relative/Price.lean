module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Ordinary.Enlarge.Quartic.Relative.Grid
public import GIReduce.Bound.Ordinary.TopPrincipal.Fourth.Charge

@[expose] public section

/-!
# Charging all cells of a relative coordinate table

The calculation uses the full chart bound of the 132nd power of the
dimension. Local coordinates, both traversals for each cell and final
scalar recovery are charged to work. Requests depend only on the
resulting table size.
-/

namespace GI.Vector.Homogeneous.Terminal.Principal.Enumeration

open GI.Faithful GI.Faithful.Ordinary.TopPrincipal GI.Bound GI.Tables GI.Enumeration
open GI.Vector.Affine.Frame.Coordinate

variable {p d n b : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {M : Affine.Frame.{0,0} p P d} (E : Engine M b) (hz : M.Bounds n)

def size : Monomial := ⟨0,132 * (12 * 14)⟩

set_option exponentiation.threshold 32768 in
theorem size_le (d : ℕ) (hn : 16 ≤ n) :
    Principal.size.eval (Scales.mk d).P n ≤ size.eval (Scales.mk d).P n := by
  rw [Principal.size,size,Monomial.eval,Monomial.eval]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right ((by decide : 0 < 16).trans_le hn) (by decide))

set_option exponentiation.threshold 32768 in
include hz in
theorem measure [DecidableEq P] (x : M.VectorPair) :
    (E.input x).measure (Relative.presentation M) ≤ size.eval (Scales.mk d).P n := by
  have hs : M.SmallTable (n^132) (E.input x) := by
    refine ⟨E.chart.small.trans ((Nat.pow_le_pow_left hz.dimension 132).trans_eq ?_), E.short x⟩
    rw [← pow_mul,← pow_mul]
  rw [size,Monomial.eval,pow_zero,one_mul,pow_mul,pow_mul]
  exact hs.presentation_measure (grow hz (Nat.le_self_pow (by decide) _))

set_option exponentiation.threshold 4096 in
include hz in
theorem allowance : E.chart.allowance ≤ n^2409 := by
  have h₂ := (by decide : 2 ≤ 16).trans hz.large
  have h₁ := Size.one ((by decide : 1 ≤ 2).trans h₂)
  have nc := E.chart.small.trans ((Nat.pow_le_pow_left hz.dimension 132).trans_eq (pow_mul _ 6 132).symm)
  have nw := Size.mul nc (Size.plus h₂ h₁ (Size.mul (Size.one h₂) hz.gens))
  have nt := Size.mul (Size.one h₂) (Size.mul nc (Size.plus h₂ nw (Size.mul nw nw)))
  have ns := Size.mul nw (Size.plus h₂ nc h₁)
  have nl := Size.plus h₂ (Size.mul hz.degree hz.degree) h₁
  rw [← sq] at nl
  exact Size.plus h₂ (Size.plus h₂ (Size.plus h₂ nt nc) ns) nl

set_option exponentiation.threshold 4096 in
include hz in
theorem cells : E.calls ≤ n^1584 :=
  E.calls_bound.trans ((Nat.pow_le_pow_left hz.dimension _).trans_eq (pow_mul _ 6 (132*2)).symm)

set_option exponentiation.threshold 4096 in
include hz in
theorem overhead : Fourth.structureCharge E ≤ n^1600 := by
  have h₂ := (by decide : 2 ≤ 16).trans hz.large
  have h₁ := Size.one ((by decide : 1 ≤ 2).trans h₂)
  have nl := Size.plus h₂ (Size.mul hz.degree hz.degree) h₁
  have nt := Size.plus h₂ (Size.mul hz.width hz.width) h₁
  rw [← sq] at nl nt
  have na := Size.mul (cells E hz) (Size.plus h₂ nl hz.gens)
  have nb := Size.mul nl (Size.mul (Size.one h₂) nt)
  have nc := (Nat.pow_le_pow_left (Size.plus h₂ hz.dimension h₁) 30).trans_eq
    (pow_mul _ _ 30).symm
  exact Size.plus h₂ (Size.plus h₂ na nb) nc

variable {β : ℕ} [Cells β]

def perCell := (cellPrice 6).plus ⟨0,2409⟩

def localWork := ((Monomial.mk 0 1585).product perCell).plus ⟨0,1600⟩

set_option exponentiation.threshold 4096 in
include hz in
theorem cell_limit :
    cellLimit β d M.dimension + E.chart.allowance ≤ perCell.eval (workScale d) n := by
  have h₂ := (by decide : 2 ≤ 16).trans hz.large
  apply le_trans _ (Monomial.plus_eval _ _ (work_pos d) h₂)
  refine Nat.add_le_add (cellLimit_le h₂ hz.dimension) ?_
  rw [Monomial.eval,pow_zero,one_mul]
  exact allowance E hz

set_option exponentiation.threshold 4096 in
include hz in
theorem fee (hb : b ≤ cellLimit β d M.dimension + E.chart.allowance) (x : M.VectorPair) :
    Fourth.fee E x ≤ localWork.eval (workScale d) n := by
  have h₂ := (by decide : 2 ≤ 16).trans hz.large
  have h := Nat.add_le_add E.limit (E.entryWork_bound x)
  rw [Nat.add_comm _ (E.calls * _),← Nat.succ_mul] at h
  rw [localWork]
  apply le_trans _ (Monomial.plus_eval _ _ (work_pos d) h₂)
  rw [Monomial.product_eval]
  simp only [Monomial.eval,pow_zero,one_mul]
  apply Nat.add_le_add _ (overhead E hz)
  exact h.trans (Nat.mul_le_mul (Size.plus h₂ (cells E hz)
    (Size.one ((by decide : 1 ≤ 2).trans h₂))) (hb.trans (cell_limit E hz)))

end GI.Vector.Homogeneous.Terminal.Principal.Enumeration
