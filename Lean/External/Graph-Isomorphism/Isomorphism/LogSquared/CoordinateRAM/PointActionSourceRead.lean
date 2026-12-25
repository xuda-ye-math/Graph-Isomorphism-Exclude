module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionSourceKnown

@[expose] public section

/-! # Read the source position uniformly for moving and pinned slots -/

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
open GI.Vector.Coordinates GI.Vector.Coordinates.Decompose.Effective
open PointBoard.RosterRead PositionTape
variable {y : α → ChiefJob} (h : ChartData Γ y)
    (i : ∀ b, Index (y b)) (hi : Num Γ (fun b => (i b).val))
variable (x : ∀ b, Slot (y b)) (hx : SlotKnown Γ y x)

variable (g : ∀ b, Tape.Element (ambientBoard (y b) (i b)))
    (hg : AmbientView Γ (fun b => ambientBoard (y b) (i b)) g)

include h hi hx hg in
theorem readSource :
    SlotKnown Γ y (fun b => sourceAt (y b) (i b) (g b) (x b)) := by
  let P := fun b => MovesHere (y b) (i b) (x b)
  apply cases_word (P := P) (mobileBit h i hi x hx)
  · let f := @Subtype.val α P
    have inc : Inclusion Γ (Γ.reindex f) f := ⟨id,fun _ _ => rfl⟩
    exact movableSource (h.pull f inc) (fun z => i (f z)) (hi.reindex f)
      (fun z => x (f z)) (Num.reindex hx f) (fun z => g (f z))
      (hg.pull inc) (fun z => z.property)
  let f := @Subtype.val α (fun b => ¬P b)
  apply Num.congr (Num.reindex hx f)
  intro z
  exact congrArg (fun a => ((slotOrder_spec (y (f z))).orderEquiv.symm a).val)
    (sourceFixed (y (f z)) (i (f z)) (g (f z)) (x (f z)) z.property).symm

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
