module

public import GITheory.LogSquared.Positions.DefectBounds
public import GITheory.LogSquared.Models.NaturalCover
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.RingTheory.PowerBasis

@[expose] public section

/-!
# Cayley-Hamilton bounds the order of a single element by the size of the vector space
-/

noncomputable section
namespace GI.LogSquared.Positions
open Module Matrix Polynomial
open scoped MatrixGroups
namespace Discrepancy
variable {F I H : Type} [Field F] [Fintype F] [Fintype I] [DecidableEq I] [Group H]

theorem matrix_period (g : GL I F) : orderOf g ≤ Fintype.card F ^ Fintype.card I := by
  classical
  let M := g.val
  have hi : IsIntegral F M := ⟨M.charpoly,M.charpoly_monic,M.aeval_self_charpoly⟩
  let p : Fin (minpoly F M).natDegree → Matrix I I F := fun i => M^i.val
  let U := Submodule.span F (Set.range p)
  have hd : finrank F U ≤ Fintype.card I := by
    refine (finrank_range_le_card p).trans ?_
    rw [Fintype.card_fin,← M.charpoly_natDegree_eq_dim]
    exact natDegree_le_of_dvd M.minpoly_dvd_charpoly M.charpoly_monic.ne_zero
  have he (j : ℕ) : M^j ∈ U := hi.mem_span_pow ⟨X^j,by rw [map_pow,aeval_X]⟩
  let f : Fin (orderOf g) → U := fun j => ⟨M^j.val,he _⟩
  have hf : Function.Injective f := by
    intro i j hij
    have hp : g^i.val = g^j.val := by
      apply Units.ext
      rw [Units.val_pow_eq_pow_val,Units.val_pow_eq_pow_val]
      exact congrArg Subtype.val hij
    exact Fin.ext (pow_injOn_Iio_orderOf i.isLt j.isLt hp)
  let _ := Fintype.ofFinite U
  have hl := Fintype.card_le_of_injective f hf
  rw [Fintype.card_fin,Module.card_eq_pow_finrank (K := F)] at hl
  exact hl.trans (Nat.pow_le_pow_right Fintype.card_pos hd)

theorem faithful_periods (f : H →* GL I F) (hf : Function.Injective f) :
    Periods H (2^(Nat.card I * Nat.clog 2 (Nat.card F))) := by
  intro x
  refine ⟨orderOf (f x),orderOf_pos _,(matrix_period _).trans ?_,hf ?_⟩
  · rw [Nat.mul_comm,pow_mul,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
    exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _
  · rw [map_pow,pow_orderOf_eq_one,map_one]

end Discrepancy
end GI.LogSquared.Positions
end

