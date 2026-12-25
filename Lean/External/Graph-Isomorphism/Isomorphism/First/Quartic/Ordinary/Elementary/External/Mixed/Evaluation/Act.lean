module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Evaluation.Blocks

@[expose] public section

/-!
# Postcomposition and conjugation in the specified coordinates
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


abbrev element (i : Fin (x.width * x.width)) := Rectangle.basis x.vectors x.vectors i

set_option maxRecDepth 4000 in
theorem coefficient (i : Fin (x.width * x.width)) (j : Fin x.count) :
    x.job.coefficient i j =
      if i.modNat.val = j.divNat.val then x.tests (finProdFinEquiv (i.divNat,j.modNat)) else 0 :=
  Rectangle.product x.operators x.vectors i j

abbrev conjugation := Evaluation.conjugation (ZMod x.p) x.D.model

theorem backward (g : x.Y.ambient) (T : x.V ≃ₗ[x.F] x.V)
    (h : ∃ c : x.Fˣ, ∀ v, T v = (c : x.F) • x.D.model.act g v) (b : End x.F x.V) :
    x.conjugation.act g⁻¹ b = T.symm.conj b := by
  obtain ⟨c,hc⟩ := h
  apply T.conj.injective
  refine (ProjectiveRight.conj_proportional (f := x.D.model.act g) hc _).trans ?_
  exact (x.conjugation.vectors.inv_act b g).trans (T.conj.apply_symm_apply b).symm

theorem conjugated (T : x.V ≃ₗ[x.F] x.V) (k l : Fin x.depth) :
    x.operators.repr (T.symm.conj (x.operators l)) k =
      x.e.repr ((x.e l.divNat * x.D.basis.repr (T (x.D.basis k.modNat.modNat)) l.modNat.modNat)
        * x.D.basis.repr (T.symm (x.D.basis l.modNat.divNat)) k.modNat.divNat) k.divNat := by
  rw [x.scalar_at,LinearEquiv.conj_apply_apply,LinearEquiv.symm_symm,
    x.apply_at,map_smul,map_smul,Finsupp.smul_apply,smul_eq_mul]

set_option maxRecDepth 4000 in
theorem acted (g : x.Y.ambient) (T : x.V ≃ₗ[x.F] x.V)
    (h : ∃ c : x.Fˣ, ∀ v, T v = (c : x.F) • x.D.model.act g v)
    (i j : Fin x.count) :
    x.tests.repr (x.job.action g i) j =
      if i.divNat.val = j.divNat.val then
        x.operators.repr (T.symm.conj (x.operators j.modNat)) i.modNat
      else 0 := by
  erw [tests,Rectangle.entry x.operators x.vectors]
  change x.vectors.repr (x.tests i (x.conjugation.act g⁻¹ (x.operators j.modNat))) j.divNat = _
  rw [x.backward g T h,tests,Rectangle.unit_eq,LinearMap.smulRight_apply,
    Basis.coord_apply,Rectangle.oneColumn]

end Cell

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.EvaluationRAM

