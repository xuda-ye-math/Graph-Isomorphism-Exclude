module

public import Isomorphism.LogSquared.CoordinateRAM.PointCutShade
public import Isomorphism.LogSquared.CoordinateRAM.PointWire

@[expose] public section

/-! # Read a letter digit directly from the four retained subsets -/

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

theorem shadeDigit (x : ∀ i, (frame (y i) (r i)).Row)
    (hx : PositionTape.Site Γ (fun i => frame (y i) (r i)) x)
    (hn : ∀ i, (frame (y i) (r i)).tag (x i) ≠ 0) (j : Fin 4) :
    Num Γ (fun i => bit ((frame (y i) (r i)).shade (x i) j = true)) := by
  choose hc t he e using fun i => (frame (y i) (r i)).positive_tag (x i) (hn i)
  have ht : Num Γ (fun i => (t i).val) := by
    apply (hx.tag.sub (Num.const Γ 1)).congr
    intro i
    rw [he i,Nat.add_sub_cancel]
  have a := retainedAt h (chartWidths h) r hr
    (fun i => (frame (y i) (r i)).origin (x i)) hx.slot hc
    (fun _ => j) (Num.const Γ j.val) t ht
  exact a.congr fun i => congrArg bit (propext (e i j).symm)

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
