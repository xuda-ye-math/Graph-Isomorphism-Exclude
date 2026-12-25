module

public import GIReduce.Vector.Homogeneous.Enumeration.Terminal.Chief.Rows.Projector

@[expose] public section

/-!
# Joint projector on the decomposed tensor space

Conjugation first identifies the slot operators over the commutant
field. In the grouped tensor basis their product acts once on each
slot, including each of the four labels on an active factor.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Chief

open GI.Vector.Coordinates GI.Vector.Source.Atoms GI.FiniteAlgebra Equiv Module
open GI.Faithful.Ordinary.Elementary.Completion.Ticket

attribute [local instance] FourthPower.spaceGroup FourthPower.spaceModule

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} [DecidableEq P] [Nontrivial N.V] {C : N.Chief}

variable (C) (main : GI.CFSG.Factors)

open FourthPower Decompose Decompose.Effective
open scoped TensorProduct Classical

variable (r : Fin (C.jointRows main).length)

def rowIdem (a : C.activeSlots) : End N.powerBase.K (Space N.powerBase.K (C.movingSpace a)) :=
  let A := fun k : Fin 4 => C.activeIdem main a ((C.atRow main r).simpleLabel a k)
  TensorProduct.map (TensorProduct.map (A 0) (A 1)) (TensorProduct.map (A 2) (A 3))

def rowFactors : ∀ i : C.activeSlots ⊕ C.otherSlots,
    End N.powerBase.K (Space N.powerBase.K (Fin (C.refinement.dim i) → N.powerBase.K))
  | .inl a => C.rowIdem main r a
  | .inr b => C.localUnit b ((C.jointRows main).get r (.inr b))

theorem rowActive_conj (a : C.activeSlots) :
    LinearEquiv.conjAlgEquiv N.powerBase.K N.fourthExtension (C.rowActive main r a) =
      onFourth ((C.refined N.powerBase.K).f (.inl a)) (C.rowIdem main r a) := by
  have he : C.rowActive main r a =
      onFourth (C.refinement.algebra (.inl a)) (C.rowIdem main r a) := by
    simp only [rowIdem,onFourth_apply,rowActive,activeProject]
  rw [he]
  exact Diagonal.native_fourth (C.refinement.algebra (.inl a)) (C.rowIdem main r a)

abbrev rowOrder := C.activeRows.map (Sum.inl (β := C.otherSlots)) ++ C.lineSlots.map Sum.inr

omit [Nontrivial N.V] in
theorem rowOrder_spec : Listing C.rowOrder := by
  refine ⟨List.nodup_append.mpr ⟨C.activeRows_spec.nodup.map Sum.inl_injective,
    C.lineSlots_spec.nodup.map Sum.inr_injective,?_⟩,?_⟩
  · intro i hi j hj e
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hi
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hj
    cases e
  · rintro (a|b)
    · exact List.mem_append_left _ (List.mem_map_of_mem (C.activeRows_spec.full a))
    · exact List.mem_append_right _ (List.mem_map_of_mem (C.lineSlots_spec.full b))

set_option maxHeartbeats 850000 in
theorem rowProject_conj :
    LinearEquiv.conjAlgEquiv N.powerBase.K N.fourthExtension (C.rowProject main r) =
      Diagonal.product (C.refined N.powerBase.K) (C.rowFactors main r) C.rowOrder := by
  simp only [rowProject,map_mul,map_list_prod,Diagonal.product,rowOrder,
    List.map_append,List.prod_append,List.map_map]
  refine congrArg₂ (· * ·) (congrArg List.prod ?_) (congrArg List.prod ?_)
  · exact List.map_congr_left fun a _ => C.rowActive_conj main r a
  · exact List.map_congr_left fun b _ =>
      C.localBlock_conj b ((C.jointRows main).get r (.inr b))

theorem rowProject_order :
    LinearEquiv.conjAlgEquiv N.powerBase.K (Diagonal.order (C.refined N.powerBase.K))
      (LinearEquiv.conjAlgEquiv N.powerBase.K N.fourthExtension (C.rowProject main r)) =
      PiTensorProduct.map (C.rowFactors main r) := by
  rw [C.rowProject_conj main r]
  exact Diagonal.ordered _ _ _ C.rowOrder_spec.nodup
    (fun i h => (h (C.rowOrder_spec.full i)).elim)

set_option maxHeartbeats 850000 in
theorem rowProject_action (v : N.Fourth) :
    let e := Diagonal.order (C.refined N.powerBase.K)
    e (N.fourthExtension (C.rowProject main r v)) =
      PiTensorProduct.map (C.rowFactors main r) (e (N.fourthExtension v)) := by
  intro e
  have h := LinearMap.congr_fun (C.rowProject_order main r) (e (N.fourthExtension v))
  change e (N.fourthExtension (C.rowProject main r
    (N.fourthExtension.symm (e.symm (e (N.fourthExtension v)))))) = _ at h
  rwa [LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply] at h

end GI.Vector.Affine.Frame.Chief

end
