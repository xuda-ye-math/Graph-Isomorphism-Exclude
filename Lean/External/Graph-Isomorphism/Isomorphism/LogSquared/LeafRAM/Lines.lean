module

public import Isomorphism.LogSquared.LeafRAM.Labels
public import Isomorphism.LogSquared.CoordinateRAM.PointRankRender

@[expose] public section

/-! # Transport in the entire label stabilizer at the original slot estimate -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 4400
set_option exponentiation.threshold 4096

namespace GI.LogSquared.Wide.Wire.LeafPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.LogSquared.Wide.Wire.RecoveryPlay GI.LogSquared.Models
open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.Vector.Source GI.LogSquared.CoreRAM
open GI.Vector.Affine.Frame.Chief
open GI.RAM.Quartic.Aligned.Common

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {k : ℕ}
variable (main : GI.CFSG) (c : CoverFacts) (pol : PolarFacts)

open GI.RAM.First.Labels CoordinatePlay
attribute [local instance] GI.Vector.Affine.Frame.FourthPower.spaceGroup
  GI.Vector.Affine.Frame.FourthPower.spaceModule
open scoped _root_.Classical

/-- The two vectors are expressed in the recovered row basis. They need
not be pure powers or even nonzero. Neither a source nor a transporter
is part of the input word. -/
structure LineQuery (k : ℕ) (main : GI.CFSG) (c : CoverFacts) (pol : PolarFacts) where
  x : Leaf k
  i : Index (x.chart main c pol)
  q : LinePair (x.chart main c pol) i

namespace LineQuery
variable {main : GI.CFSG} {c : CoverFacts} {pol : PolarFacts}
    (r : LineQuery k main c pol)

abbrev site := r.x.chart main c pol

def packet :=
  Driver.frame r.x.body ++ header r.i.val
    (Driver.frame (SampleChart.encode r.site r.i r.q.1) ++ SampleChart.encode r.site r.i r.q.2)

def output := LinePair.bits r.site r.i r.q

theorem computes : ∃ z : GI.Tables.Answer (stabilizerAt r.site r.i),
    r.output = Solvable.reply (rowAct r.site r.i) z ∧
      GI.FiniteAlgebra.Transport.answers z =
        LineCorrection.lines ((CoordinatePlay.family r.site).fixed (atRow r.site r.i)) r.q.1 r.q.2 :=
  ⟨(LinePair.answer r.site r.i r.q).answer,rfl,LinePair.exact_answer r.site r.i r.q⟩

variable (main : GI.CFSG) (c : CoverFacts) (pol : PolarFacts) (k : ℕ)

theorem measured :
    Executes (fun r : LineQuery k main c pol => r.x.d) packet output := by
  apply execute
  intro α Γ r h
  unfold packet at h
  obtain ⟨data,tail⟩ := fromFrame main c pol (x := fun b => (r b).x) h
  unfold header at tail
  obtain ⟨hi,s⟩ := readNat tail
  obtain ⟨left,right⟩ := Fields.split s
  exact LinePair.read data (columns _ data) (fun b => (r b).i) hi (fun b => (r b).q)
    left right (StackRead.ProductRead.Query.classifiedRows main c pol)

end LineQuery

end GI.LogSquared.Wide.Wire.LeafPlay
end
