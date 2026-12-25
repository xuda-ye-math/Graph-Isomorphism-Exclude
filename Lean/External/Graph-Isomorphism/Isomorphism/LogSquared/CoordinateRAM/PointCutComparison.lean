module

public import Isomorphism.LogSquared.CoordinateRAM.PointCutDigit
public import Isomorphism.LogSquared.CoordinateRAM.PointCutMembership

@[expose] public section

/-! # Test equality with a letter color, including the case of a block on the left -/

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

namespace JobTape

open PositionTape
variable {y : α → ChiefJob} (h : ChartData Γ y)
    (r : ∀ i, Index (y i)) (hr : Num Γ (fun i => (r i).val))
include h hr

omit h hr in
private theorem bool_iff (a b : Bool) : (a = true ↔ b = true) ↔ a = b := by
  cases a <;> cases b <;> decide

theorem compareShade (x z : ∀ i, (frame (y i) (r i)).Row)
    (hx : PositionTape.Site Γ (fun i => frame (y i) (r i)) x)
    (hz : PositionTape.Site Γ (fun i => frame (y i) (r i)) z)
    (hn : ∀ i, (frame (y i) (r i)).tag (z i) ≠ 0) :
    Num Γ (fun i => bit ((frame (y i) (r i)).tag (x i) ≠ 0 ∧
      (frame (y i) (r i)).origin (x i) = (frame (y i) (r i)).origin (z i) ∧
      (frame (y i) (r i)).shade (x i) = (frame (y i) (r i)).shade (z i))) := by
  let P := fun i => (frame (y i) (r i)).tag (x i) ≠ 0
  let e := @Subtype.val α P
  let Δ := Γ.reindex e
  have inc : Inclusion Γ Δ e := ⟨id,fun _ _ => rfl⟩
  have hx' : PositionTape.Site Δ (fun i => frame (y (e i)) (r (e i))) (fun i => x (e i)) :=
    ⟨hx.slot.weaken inc,hx.tag.weaken inc⟩
  apply PointBoard.guarded (P := P) (bit_not (bit_isZero hx.tag))
  refine bit_and ((hx.sameSlot hz).weaken inc) ?_
  apply Num.congr (fixedFamily (fun i j => (frame (y (e i)) (r (e i))).shade (x (e i)) j =
    (frame (y (e i)) (r (e i))).shade (z (e i)) j) ?_)
  · exact fun _ => congrArg bit (propext funext_iff.symm)
  intro j
  have a := shadeDigit (h.pull e inc) (fun i => r (e i)) (hr.weaken inc)
    (fun i => x (e i)) hx' (fun i => i.property) j
  have b := (shadeDigit h r hr z hz hn j).weaken inc
  exact (GI.RAM.First.Affine.Chart.Letters.equivalent a b).congr fun _ =>
    congrArg bit (propext (bool_iff _ _))

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
