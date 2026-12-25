module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionScaleRegion

@[expose] public section

/-! # Merge normalized moving coefficients with the unchanged stationary ones -/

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

theorem scaledCells (a : Scale) (p : MovingRead a) (q : CellRead Retained) :
  ∀ (y : α → ChiefJob), ChartData Γ y →
    ∀ i : ∀ b, Index (y b), Num Γ (fun b => (i b).val) →
    PermList Γ (fun b => cutRows (y b) (i b)) →
    ∀ g : ∀ b, Tape.Element (ambientBoard (y b) (i b)),
      AmbientView Γ (fun b => ambientBoard (y b) (i b)) g →
    let z := fun b => tensorGrid (y b) (i b) (g b)
    (∀ b, (z b).m ≠ 0) →
    ∀ x : ∀ b, (z b).X, SlotKnown Γ y (fun b => gridSlot (y b) (i b) (g b) (x b)) →
    ∀ r : ∀ b, Fin ((z b).width (x b)), Num Γ (fun b => (r b).val) →
    ∀ s : ∀ b, Fin ((z b).width ((z b).origin (x b))), Num Γ (fun b => (s b).val) →
    Word Γ (fun b => row (Coordinates.fromBasis (y b).D.scalarBasis).tests
      (((z b).rescale (a (y b) (i b) (g b))).value (x b) (r b) (s b))) := by
  intro y h i hi cut g hg z hn x hx r hr s hs
  let T := fun b => Placed (y b) (i b) (gridSlot (y b) (i b) (g b) (x b))
  apply cases_word (P := T) (placedTest y h i hi _ hx)
  · let e := @Subtype.val α T
    have inc : Inclusion Γ (Γ.reindex e) e := ⟨id,fun _ _ => rfl⟩
    exact p _ (h.pull e inc) (fun w => i (e w)) (hi.reindex e) (cut.weaken inc)
      (fun w => g (e w)) (hg.pull inc) (fun w => hn (e w)) (fun w => x (e w))
      (Num.reindex hx e) (fun w => w.property)
      (fun w => r (e w)) (hr.reindex e) (fun w => s (e w)) (hs.reindex e)
  let e := @Subtype.val α (fun b => ¬T b)
  have inc : Inclusion Γ (Γ.reindex e) e := ⟨id,fun _ _ => rfl⟩
  apply (stationaryCells q _ (h.pull e inc) (fun w => i (e w)) (hi.reindex e) (cut.weaken inc)
    (fun w => g (e w)) (hg.pull inc) (fun w => hn (e w)) (fun w => x (e w))
    (Num.reindex hx e) (fun w => w.property)
    (fun w => r (e w)) (hr.reindex e) (fun w => s (e w)) (hs.reindex e)).congr
  intro w
  exact congrArg (row (Coordinates.fromBasis (y (e w)).D.scalarBasis).tests)
    (stationaryScale (y (e w)) (i (e w)) (g (e w)) a (x (e w)) w.property
      (r (e w)) (s (e w))).symm

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
