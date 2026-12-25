module

public import GIReduce.LogSquared.Coordinates.PhysicalAction

@[expose] public section

/-! # Exactly one local comparison per active or spectral slot -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native

open GI.FiniteAlgebra GI.Vector.Coordinates Module
open GI.Vector.Affine GI.LogSquared.Models
open GI.Vector.Coordinates.Decompose.Effective
open scoped TensorProduct
attribute [local instance] Frame.FourthPower.spaceGroup Frame.FourthPower.spaceModule
variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} [Nontrivial N.V] [DecidableEq P] (C : N.Chief)

namespace Physical
variable (c : CoverFacts) (main : GI.CFSG)


variable (i k : Row C c main) (g : N.G)

def moves (x : C.activeSlots) : Prop :=
  (joined C c main).labels.act (label C c main i) g (.inl x) =
    label C c main k (.inl x)

abbrev spectral (i : Row C c main) (j : C.otherSlots) : Fin (C.lineCount j) :=
  (rows C c main).get i (.inl (.inr j))

set_option maxHeartbeats 700000 in
theorem spectral_test (j : C.otherSlots) :
    (joined C c main).labels.act (label C c main i) g (.inr j) =
        label C c main k (.inr j) ↔
      C.testLine j g (spectral C c main i j) (spectral C c main k j) = true := by
  rw [C.testLine_spec]
  let a := (C.numbered j).1.labels.act ((C.numbered j).2 (spectral C c main i j)) g
  let b := (C.numbered j).2 (spectral C c main k j)
  change (a, ()) = (b, ()) ↔ a = b
  exact ⟨fun h => congrArg Prod.fst h, fun h => Prod.ext h rfl⟩

theorem action_test :
    ((joined C c main).relabel (label C c main)).toPerm g i = k ↔
      (∀ x, moves C c main i k g⁻¹ x) ∧
      ∀ j, C.testLine j g⁻¹ (spectral C c main i j) (spectral C c main k j) = true := by
  change (label C c main).symm ((joined C c main).labels.act (label C c main i) g⁻¹) = k ↔ _
  rw [Equiv.symm_apply_eq]
  constructor
  · exact fun h => ⟨fun x => congrFun h (.inl x),
      fun j => (spectral_test C c main i k g⁻¹ j).mp (congrFun h (.inr j))⟩
  rintro ⟨ha,hb⟩
  funext z
  change C.activeSlots ⊕ C.otherSlots at z
  exact match z with
  | .inl x => ha x
  | .inr j => (spectral_test C c main i k g⁻¹ j).mpr (hb j)

end Physical

end GI.LogSquared.Coordinates.Native
end
