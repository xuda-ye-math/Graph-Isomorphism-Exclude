module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionRender
public import Isomorphism.LogSquared.CoordinateRAM.PointActionEither

@[expose] public section

/-! # Read the complete ordered list of active and line slots -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Quartic GI.LogSquared.Wide.Wire.RecoveryPlay
open GI.LogSquared.Models GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.Vector.Source GI.RAM.First.Quartic.Inflation.Affine
open GI.RAM.First.Quartic.LabelScheme
attribute [local instance] GI.Vector.Affine.Frame.FourthPower.spaceGroup
  GI.Vector.Affine.Frame.FourthPower.spaceModule
open scoped _root_.Classical


open GI.FiniteAlgebra GI.Vector.Affine PointBoard
open GI.FiniteAlgebra.ExtensionRows
open scoped TensorProduct
namespace JobTape

open GI.Vector.Coordinates.Decompose.Effective

abbrev Slot (y : ChiefJob) := y.D.activeSlots ⊕ y.D.otherSlots

def slotOrder (y : ChiefJob) : List (Slot y) :=
  y.D.activeRows.map Sum.inl ++ y.D.lineSlots.map Sum.inr

theorem slotOrder_spec (y : ChiefJob) : Listing (slotOrder y) := by
  have hs := y.D.activeRows_spec
  have ht := y.D.lineSlots_spec
  refine ⟨List.nodup_append.mpr ⟨hs.nodup.map Sum.inl_injective,
    ht.nodup.map Sum.inr_injective, ?_⟩,?_⟩
  · intro i hi j hj h
    subst j
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hi
    obtain ⟨z,_,h⟩ := List.mem_map.mp hj
    cases h
  · rintro (x|z)
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨x,hs.full x,rfl⟩)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨z,ht.full z,rfl⟩)

theorem slotLength {y : α → ChiefJob} (h : ChartData Γ y) :
    Num Γ (fun i => (slotOrder (y i)).length) := by
  apply ((layers h).activeLength.add (layers h).lineLength).congr
  intro i
  simp only [slotOrder,List.length_append,List.length_map]

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
