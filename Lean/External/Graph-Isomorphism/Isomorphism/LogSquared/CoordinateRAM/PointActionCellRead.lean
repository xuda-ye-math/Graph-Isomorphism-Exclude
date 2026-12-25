module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionScalarBit

@[expose] public section

/-! # State a single local query and discharge the scalar case -/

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
open GI.RAM.Quartic.Elimination

abbrev Region := ∀ y : ChiefJob, Index y → Slot y → Prop

def CellRead (P : Region) : Prop :=
  ∀ {α : Type} {Γ : Formula.Context α} (y : α → ChiefJob), ChartData Γ y →
    ∀ i : ∀ b, Index (y b), Num Γ (fun b => (i b).val) →
    PermList Γ (fun b => cutRows (y b) (i b)) →
    ∀ g : ∀ b, Tape.Element (ambientBoard (y b) (i b)),
      AmbientView Γ (fun b => ambientBoard (y b) (i b)) g →
    let z := fun b => tensorGrid (y b) (i b) (g b)
    (∀ b, (z b).m ≠ 0) →
    ∀ x : ∀ b, (z b).X, SlotKnown Γ y (fun b => gridSlot (y b) (i b) (g b) (x b)) →
    (∀ b, P (y b) (i b) (gridSlot (y b) (i b) (g b) (x b))) →
    ∀ r : ∀ b, Fin ((z b).width (x b)), Num Γ (fun b => (r b).val) →
    ∀ s : ∀ b, Fin ((z b).width ((z b).origin (x b))), Num Γ (fun b => (s b).val) →
    Word Γ (fun b => row (Coordinates.fromBasis (y b).D.scalarBasis).tests
      ((z b).value (x b) (r b) (s b)))

abbrev OnLine : Region := fun y _ x => ScalarSlot y x
abbrev OffLine : Region := fun y _ x => ¬ScalarSlot y x
abbrev Placed : Region := fun y i x => MovesHere y i x
abbrev Retained : Region := fun y i x => ¬MovesHere y i x ∧ ¬ScalarSlot y x

theorem scalarEntries : CellRead OnLine := by
  intro α Γ y h i _ _ g _ z _ x _ hl r _ s _
  apply (h.data.scalarBasis (fun b => (y b).D)).one.congr
  intro b
  exact congrArg (row (Coordinates.fromBasis (y b).D.scalarBasis).tests)
    (gridOne (y b) (i b) (g b) (x b) (hl b) (r b) (s b)).symm

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
