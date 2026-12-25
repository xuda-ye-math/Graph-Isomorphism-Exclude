module

public import GIReduce.Vector.Homogeneous.Enumeration.Terminal.Chief.Rows.Projector

@[expose] public section

/-!
# The two matrix products of a joint projector
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Chief

open GI.Vector.Coordinates GI.Vector.Source.Atoms GI.FiniteAlgebra Equiv Module
open GI.Faithful.Ordinary.Elementary.Completion.Ticket

attribute [local instance] FourthPower.spaceGroup FourthPower.spaceModule

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} [DecidableEq P] [Nontrivial N.V] {C : N.Chief}

variable (C) (main : GI.CFSG.Factors)

open Decompose.Effective
open scoped Kronecker Classical

variable (r : Fin (C.jointRows main).length)

abbrev activeMatrixAt (a : C.activeSlots) (k : Fin 4) :=
  LinearMap.toMatrixAlgEquiv N.ambientBasis
    (C.activeProject main a ((C.atRow main r).simpleLabel a k))

theorem activeMatrixAt_four (a : C.activeSlots) :
    let T := C.activeMatrixAt main r a
    LinearMap.toMatrixAlgEquiv N.ambientFourthBasis (C.rowActive main r a) =
      (T 0 ⊗ₖ T 1) ⊗ₖ (T 2 ⊗ₖ T 3) := by
  simp only [Frame.ambientFourthBasis,rowActive,activeMatrixAt,fourBasis,Spectrum.tensor_matrix]

theorem rowProject_matrix :
    LinearMap.toMatrixAlgEquiv N.ambientFourthBasis (C.rowProject main r) =
      (C.activeRows.map (fun a =>
        LinearMap.toMatrixAlgEquiv N.ambientFourthBasis (C.rowActive main r a))).prod *
      (C.lineSlots.map (fun j => C.localMatrix j ((C.jointRows main).get r (.inr j)))).prod := by
  rw [rowProject,map_mul,map_list_prod,map_list_prod,List.map_map,List.map_map]
  rfl

end GI.Vector.Affine.Frame.Chief

end
