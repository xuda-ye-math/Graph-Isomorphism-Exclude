module

public import Isomorphism.LogSquared.CoordinateRAM.PointWire
public import Isomorphism.LogSquared.CoordinateRAM.PointPlaceCap
public import Isomorphism.LogSquared.CoordinateRAM.PointHeavyRead
public import Isomorphism.LogSquared.CoordinateRAM.PointPlainWeight
public import Isomorphism.LogSquared.CoordinateRAM.RowScan
public import Isomorphism.LogSquared.CoordinateRAM.RowThreshold

@[expose] public section

/-! # The concrete chart supplies the weight tests on every reached plain slot -/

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
open GI.RAM.First.Quartic.OrbitScan GI.Vector.Coordinates PositionTape
variable {y : α → ChiefJob} (h : ChartData Γ y)
    (r : ∀ i, Index (y i)) (hr : Num Γ (fun i => (r i).val))

include h in
theorem plainWeight (a : ∀ i, (y i).D.activeSlots)
    (ha : Spectral.At Γ (fun i => (y i).D.activeRows) a)
    (plain : ∀ i, ¬compress (y i).D (a i)) :
    Num Γ (fun i => weightAt (y i).D (a i) (orbits (y i).D)) := by
  have hb := (orbitData (layers h) a ha).1
  have hc := fun i => Physical.firstPlain (y i).D (a i) (plain i)
  have t := readOutcomeWeight (layers h) _ hb (fun i => (y i).main) h.scale hc
  apply Num.congr t
  intro i
  unfold Branch.selectedWeight weightAt
  cases outcome (y i).D ((orbits (y i).D).embed ((orbits (y i).D).kind (a i))) <;> rfl

include h hr in
theorem heavyRows : Branch.HeavyAt Γ (fun i => branch (y i) (r i)) := by
  apply Branch.readHeavy (selected h r hr)
  · exact fun a ha => compression (layers h) a ha
  · exact threshold_num h
  · intro β Δ e inc a ha plain
    exact plainWeight (h.pull e inc) a ha plain

include h hr in
theorem names (l : PointBoard.Lengths Γ (fun i => (branch (y i) (r i)).board)) :
    PointBoard.Names Γ (fun i => (branch (y i) (r i)).board) where
  toLengths := l
  heavy := by
    intro β Δ e inc k hk
    have t := heavyRows (h.pull e inc) (fun i => r (e i)) (hr.weaken inc)
    dsimp only [Branch.HeavyAt, Function.comp_apply] at t
    with_reducible_and_instances exact t k hk

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
