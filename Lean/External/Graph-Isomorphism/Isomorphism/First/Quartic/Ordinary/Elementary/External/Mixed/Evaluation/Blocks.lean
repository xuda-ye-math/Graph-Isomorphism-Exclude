module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Evaluation.Rectangular

@[expose] public section

/-!
# Reading the scalar-major vector and endomorphism bases
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.EvaluationRAM

open Formula Image GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.Position.Batches GI.Position.Batches.Mixed GI.Position.Equalizer
open GI.Vector.Affine.Frame.Coordinate


open GI.Primitive
open scoped GI.Position.Batches.Evaluation

namespace Cell

variable (x : Cell)


abbrev width := x.k * x.n
abbrev depth := x.k * (x.n*x.n)
abbrev count := x.width * x.depth

abbrev vectors := (x.e.smulTower x.D.basis).reindex finProdFinEquiv
abbrev elements := Rectangle.basis x.D.basis x.D.basis
abbrev operators := (x.e.smulTower x.elements).reindex finProdFinEquiv
abbrev tests := Rectangle.basis x.operators x.vectors
abbrev U := End x.F x.V →ₗ[ZMod x.p] x.V

theorem vector_at (j : Fin x.width) :
    x.vectors j = x.e j.divNat • x.D.basis j.modNat := by
  rw [vectors,Basis.reindex_apply,Basis.smulTower_apply]
  rfl

theorem coordinate_at (v : x.V) (j : Fin x.width) :
    x.vectors.repr v j = x.e.repr (x.D.basis.repr v j.modNat) j.divNat := by
  rw [vectors,Basis.repr_reindex_apply,Basis.smulTower_repr]
  rfl

theorem operator_at (j : Fin x.depth) :
    x.operators j = x.e j.divNat • x.elements j.modNat := by
  rw [operators,Basis.reindex_apply,Basis.smulTower_apply]
  rfl

theorem scalar_at (T : End x.F x.V) (j : Fin x.depth) :
    x.operators.repr T j = x.e.repr (x.D.basis.repr
      (T (x.D.basis j.modNat.modNat)) j.modNat.divNat) j.divNat := by
  rw [operators,Basis.repr_reindex_apply,Basis.smulTower_repr]
  exact congrArg (fun y => x.e.repr y j.divNat) (Rectangle.entry _ _ T j.modNat)

theorem apply_at (v : x.V) (j : Fin x.depth) :
    x.operators j v =
      (x.e j.divNat * x.D.basis.repr v j.modNat.modNat) • x.D.basis j.modNat.divNat := by
  rw [x.operator_at,elements,Rectangle.unit_eq,LinearMap.smul_apply,
    LinearMap.smulRight_apply,Basis.coord_apply,mul_smul]

abbrev vector (v : x.V) : x.U := Evaluation.endEval (ZMod x.p) v

theorem coordinate_test (v : x.V) (j : Fin x.count) :
    x.tests.repr (x.vector v) j =
      if j.modNat.modNat.divNat.val = j.divNat.modNat.val then
        x.e.repr (x.e j.modNat.divNat * x.D.basis.repr v j.modNat.modNat.modNat) j.divNat.divNat
      else 0 := by
  rw [tests,Rectangle.entry,x.coordinate_at]
  change x.e.repr (x.D.basis.repr (x.operators j.modNat v) j.divNat.modNat) j.divNat.divNat = _
  rw [x.apply_at,Rectangle.oneColumn]
  split <;> simp

end Cell

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.EvaluationRAM

