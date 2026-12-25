module

public import Isomorphism.LogSquared.CoordinateRAM.PointSpanReaders

@[expose] public section

/-! # Discharge span traversal at each scheduled sample from the product leaves -/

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
open PointBoard PointBoard.BranchPlan GI.LogSquared.Positions.Mixed.Chart

def work (y : ChiefJob) (r : Index y) (q : LinePair y r) :
    let _ := (schedule y r q).types
    ProductWork (d := (schedule y r q).program) (stored y r q) := by
  let _ := Fintype.ofFinite (Native.Whole y.D y.covers y.main (orbits y.D))
  exact Tape.scheduledWork y.D y.covers y.main (atRow y r) (slots y) y.polar (dimension y) q

variable {y : α → ChiefJob} (r : ∀ i, Index (y i)) (q : ∀ i, LinePair (y i) (r i))

def ProductReaders (Γ : Formula.Context α) : Prop :=
  let _ : ∀ i, Fintype (delivery (y i) (r i) (q i)).board.I :=
    fun i => (schedule (y i) (r i) (q i)).types
  ReadLeaves (d := fun i => (schedule (y i) (r i) (q i)).program)
    (u := fun i => stored (y i) (r i) (q i)) (fun i => work (y i) (r i) (q i)) Γ

theorem deliverySpans (h : ChartData Γ y) (hr : Num Γ (fun i => (r i).val))
    (g : PermList Γ (fun i => cutRows (y i) (r i)))
    (t : CoverTests Γ (fun i => (delivery (y i) (r i) (q i)).board))
    (read : ProductReaders r q Γ) :
    let _ : ∀ i, Fintype (delivery (y i) (r i) (q i)).board.I :=
      fun i => (schedule (y i) (r i) (q i)).types
    ReadSpans (d := fun i => (schedule (y i) (r i) (q i)).program)
      (fun i => stored (y i) (r i) (q i)) Γ := by
  let _ : ∀ i, Fintype (delivery (y i) (r i) (q i)).board.I :=
    fun i => (schedule (y i) (r i) (q i)).types
  have a := fun i => linked (y i) (r i) (q i)
  unfold MatchesRow at a
  have p := prepare h r hr (fun i => (a i).same) t.toLengths
  have price := (rowPrice h r).congr fun i =>
    congrArg (fun b : PointBoard => rowCap b.u (width (y i))) (a i).same
  obtain ⟨c,s⟩ := rowColors h r hr g (fun i => (a i).same)
  unfold ProductReaders at read
  with_reducible_and_instances
    exact BranchPlan.spans (d := fun i => (schedule (y i) (r i) (q i)).program)
      (u := fun i => stored (y i) (r i) (q i)) (fun i => work (y i) (r i) (q i))
      p price t c s read

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
