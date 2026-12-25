module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionCellRead

@[expose] public section

/-! # Dispatch local matrix queries using readable position tests -/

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

def ReadRegion (P : Region) : Prop :=
  ∀ {α : Type} {Γ : Formula.Context α} (y : α → ChiefJob), ChartData Γ y →
    ∀ i : ∀ b, Index (y b), Num Γ (fun b => (i b).val) →
    ∀ x : ∀ b, Slot (y b), SlotKnown Γ y x → Num Γ (fun b => bit (P (y b) (i b) (x b)))

theorem cellCases {P Q L R : Region} (test : ReadRegion Q)
    (left : ∀ y i x, P y i x → Q y i x → L y i x)
    (right : ∀ y i x, P y i x → ¬Q y i x → R y i x)
    (hl : CellRead L) (hr : CellRead R) : CellRead P := by
  intro α Γ y h i hi cut g hg z hn x hx hp r hrow s hs
  let T := fun b => Q (y b) (i b) (gridSlot (y b) (i b) (g b) (x b))
  apply cases_word (P := T) (test y h i hi _ hx)
  · let e := @Subtype.val α T
    have inc : Inclusion Γ (Γ.reindex e) e := ⟨id,fun _ _ => rfl⟩
    exact hl _ (h.pull e inc) (fun w => i (e w)) (hi.reindex e) (cut.weaken inc)
      (fun w => g (e w)) (hg.pull inc) (fun w => hn (e w)) (fun w => x (e w))
      (Num.reindex hx e) (fun w => left _ _ _ (hp (e w)) w.property)
      (fun w => r (e w)) (hrow.reindex e) (fun w => s (e w)) (hs.reindex e)
  let e := @Subtype.val α (fun b => ¬T b)
  have inc : Inclusion Γ (Γ.reindex e) e := ⟨id,fun _ _ => rfl⟩
  exact hr _ (h.pull e inc) (fun w => i (e w)) (hi.reindex e) (cut.weaken inc)
    (fun w => g (e w)) (hg.pull inc) (fun w => hn (e w)) (fun w => x (e w))
    (Num.reindex hx e) (fun w => right _ _ _ (hp (e w)) w.property)
    (fun w => r (e w)) (hrow.reindex e) (fun w => s (e w)) (hs.reindex e)

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
