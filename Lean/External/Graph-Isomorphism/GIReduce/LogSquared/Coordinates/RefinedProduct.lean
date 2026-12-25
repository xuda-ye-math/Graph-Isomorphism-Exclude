module

public import GIReduce.LogSquared.Coordinates.RefinedFactors

@[expose] public section

/-! # The two ordered products give the tensor product in the decomposed basis -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native

open GI.Vector.Affine GI.LogSquared.Models
open scoped TensorProduct
attribute [local instance] Frame.FourthPower.spaceGroup Frame.FourthPower.spaceModule

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} [Nontrivial N.V] [DecidableEq P] (C : N.Chief)

open GI.Vector.Coordinates GI.Vector.Affine.Frame GI.FiniteAlgebra Module
open FourthPower Decompose Decompose.Effective
open scoped _root_.Classical

namespace Physical
variable (c : CoverFacts) (main : GI.CFSG) (r : Physical.Row C c main)

variable (A : ∀ i, ActiveEnd C i)

abbrev onActive (i : C.activeSlots) (T : ActiveEnd C i) :=
  onFourth (C.refinement.algebra (.inl i)) T

def projector : End N.powerBase.K N.Fourth :=
  (C.activeRows.map fun i => onActive C i (A i)).prod *
    (C.lineSlots.map fun b => C.localBlock b (spectral C c main r b)).prod

theorem conjugate :
    LinearEquiv.conjAlgEquiv N.powerBase.K N.fourthExtension (projector C c main r A) =
      Diagonal.product (C.refined N.powerBase.K) (factors C c main r A) C.rowOrder := by
  simp only [projector,map_mul,map_list_prod,Diagonal.product,Frame.Chief.rowOrder,
    List.map_append,List.prod_append,List.map_map]
  refine congrArg₂ (· * ·) (congrArg List.prod ?_) (congrArg List.prod ?_)
  · exact List.map_congr_left fun i _ =>
      Diagonal.native_fourth (C.refinement.algebra (.inl i)) (A i)
  exact List.map_congr_left fun b _ => C.localBlock_conj b (spectral C c main r b)

theorem ordered_projector :
    LinearEquiv.conjAlgEquiv N.powerBase.K (Diagonal.order (C.refined N.powerBase.K))
      (LinearEquiv.conjAlgEquiv N.powerBase.K N.fourthExtension (projector C c main r A)) =
      PiTensorProduct.map (factors C c main r A) := by
  rw [conjugate]
  exact Diagonal.ordered _ _ _ C.rowOrder_spec.nodup
    (fun i h => (h (C.rowOrder_spec.full i)).elim)

private theorem act_conj {K X Y Z : Type} [Field K] [AddCommGroup X] [AddCommGroup Y]
    [AddCommGroup Z] [Module K X] [Module K Y] [Module K Z]
    (f : X ≃ₗ[K] Y) (e : Y ≃ₗ[K] Z) (T : End K X) (B : End K Z)
    (h : LinearEquiv.conjAlgEquiv K e (LinearEquiv.conjAlgEquiv K f T) = B) (v : X) :
    e (f (T v)) = B (e (f v)) := by
  rw [← h]
  change _ = e (f (T (f.symm (e.symm (e (f v))))))
  rw [LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply]

theorem projector_action (v : N.Fourth) :
    let e := Diagonal.order (C.refined N.powerBase.K)
    e (N.fourthExtension (projector C c main r A v)) =
      PiTensorProduct.map (factors C c main r A) (e (N.fourthExtension v)) := by
  intro e
  exact act_conj N.fourthExtension e _ _ (ordered_projector C c main r A) v

end Physical

end GI.LogSquared.Coordinates.Native
end
