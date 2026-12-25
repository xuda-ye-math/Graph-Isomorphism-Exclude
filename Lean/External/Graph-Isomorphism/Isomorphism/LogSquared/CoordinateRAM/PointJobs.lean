module

public import Isomorphism.LogSquared.CoordinateRAM.PointChosen
public import Isomorphism.LogSquared.CoordinateRAM.PointWidths
public import Isomorphism.LogSquared.CoordinateRAM.SignalAction
public import Isomorphism.LogSquared.CoordinateRAM.KeptSlots

@[expose] public section

/-! # Select positions using the chief job and the given row number -/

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

abbrev frame (x : ChiefJob) (k : Index x) :=
  Tape.input x.D x.covers x.main (atRow x k)

abbrev branch (x : ChiefJob) (k : Index x) :=
  let _ := Fintype.ofFinite (Native.Whole x.D x.covers x.main (orbits x.D))
  Tape.chosenBranch x.D x.covers x.main (atRow x k) (slots x)

variable {y : α → ChiefJob} (h : ChartData Γ y)
    (r : ∀ i, Index (y i)) (hr : Num Γ (fun i => (r i).val))

include h hr

theorem selection : PositionTape.Selection Γ (fun i => frame (y i) (r i)) where
  count := (layers h).activeLength
  compresses inc j hj :=
    compression (layers (h.pull _ inc)) _ ⟨j,hj,fun _ => rfl⟩
  large inc j hj :=
    largeAt (h.pull _ inc) (fun i => r _) (hr.weaken inc) _ ⟨j,hj,fun _ => rfl⟩
  refineAt := by
    intro β Δ e inc j hj plain
    let t := h.pull e inc
    let a := fun i => (y (e i)).D.activeRows.get (j i)
    have ha : Spectral.At Δ (fun i => (y (e i)).D.activeRows) a := ⟨j,hj,fun _ => rfl⟩
    exact extraFlag (layers t) (fun i => Physical.first (y (e i)).D (a i))
      (orbitData (layers t) a ha).1 (fun i => (y (e i)).main) t.scale
      (fun i => Physical.firstPlain (y (e i)).D (a i) (plain i))
  colors := by
    intro β Δ e inc j hj big
    let t := h.pull e inc
    let a := fun i => (y (e i)).D.activeRows.get (j i)
    have ha : Spectral.At Δ (fun i => (y (e i)).D.activeRows) a := ⟨j,hj,fun _ => rfl⟩
    have hc : ∀ i, compress (y (e i)).D (a i) := fun i => (big i).choose
    let n := fun i => Physical.count (y (e i)).D (a i) (hc i)
    let step : Inclusion Δ (Δ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
    have z := t.pull _ step
    refine ⟨letterCount (layers t) a ha t.degree hc,fun k => ?_⟩
    exact retainedAt z (chartWidths z) (fun b => r (e b.1)) ((hr.weaken inc).liftFin n)
      (fun b => a b.1) (ha.liftFin n) (fun b => hc b.1)
      (fun _ => k) (Num.const _ k.val) Sigma.snd (Num.finIndex Δ n)

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
