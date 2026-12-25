module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionFrameData

@[expose] public section

/-! # Pair a measured operator with the opposite matrix unit -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Quartic GI.FiniteAlgebra Module GI.RAM.Quartic.Elimination
open GI.Vector.Coordinates GI.Vector.Coordinates.Decompose.Effective
open scoped TensorProduct
namespace TensorEntry
variable {p k : α → ℕ} [∀ i, Fact (p i).Prime]
    {K : α → Type} [∀ i, Field (K i)] [∀ i, Algebra (ZMod (p i)) (K i)]
    {b : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (K i)}

open GI.Vector.Coordinates.Decompose
variable {F S U : Type} [Field F] [AddCommGroup U] [Module F U] {m : ℕ}
    (c : Basis S F U) (d : Basis (Fin m) F U) (T : End F U)

theorem trace_pair (r s : S) :
    (∑ t, ∑ u, d.repr (Units.matrix c s r (d t)) u * d.repr (T (d u)) t) =
      c.repr (T (c s)) r := by
  have he (t : Fin m) :
      (∑ u, d.repr (Units.matrix c s r (d t)) u * d.repr (T (d u)) t) =
        d.repr (T (c s)) t * c.repr (d t) r := by
    have h := congrArg (fun z => d.coord t (T z)) (d.sum_repr (Units.matrix c s r (d t)))
    simp only [map_sum,map_smul,smul_eq_mul,Basis.coord_apply] at h
    rw [h,Units.matrix,LinearMap.smulRight_apply, Basis.coord_apply,
      map_smul,map_smul,Finsupp.smul_apply,smul_eq_mul,mul_comm]
  simp_rw [he]
  simpa only [map_sum,map_smul,smul_eq_mul,Basis.coord_apply] using
    congrArg (c.coord r) (d.sum_repr (T (c s)))

end TensorEntry

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
