module

public import GIReduce.LogSquared.Coordinates.ExtraProjector

@[expose] public section

/-! # A rank-one section written as a single row of matrix units -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native

open GI.FiniteAlgebra GI.Vector.Coordinates Module
open scoped TensorProduct
namespace TensorIndex
variable {E V : Type} [Field E] [AddCommGroup V] [Module E V] {n : ℕ}
    (b : Basis (Fin n) E V)

def axisUnit (i j : Fin n) : End E V := (b.coord j).smulRight (b i)

theorem axisUnit_apply (i j k : Fin n) :
    axisUnit b i j (b k) = if k = j then b i else 0 := by
  simp [axisUnit,Basis.coord_apply,Basis.repr_self,Finsupp.single_apply,eq_comm]

def rankRow (f : Dual E V) (i : Fin n) : End E V :=
  ∑ j, (f (b j) * (f (b i))⁻¹) • axisUnit b i j

theorem rankRow_apply (f : Dual E V) (i : Fin n) (v : V) :
    rankRow b f i v = f v • ((f (b i))⁻¹ • b i) := by
  have e : rankRow b f i = f.smulRight ((f (b i))⁻¹ • b i) := by
    apply b.ext
    intro k
    simp [rankRow,LinearMap.sum_apply,axisUnit_apply,smul_smul]
  rw [e]
  rfl

theorem rank_preserves (f : Dual E V) (i : Fin n) (hi : f (b i) ≠ 0) :
    PreservesQuotient f (rankRow b f i) := by
  constructor
  · intro v
    rw [rankRow_apply,map_smul,map_smul,smul_eq_mul,smul_eq_mul,inv_mul_cancel₀ hi,mul_one]
  intro v hv
  rw [rankRow_apply,hv,zero_smul]

end TensorIndex

end GI.LogSquared.Coordinates.Native
end
