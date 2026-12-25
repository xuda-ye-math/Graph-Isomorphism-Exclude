module

public import Isomorphism.LogSquared.CoordinateRAM.PointRankReserveSpace
public import Isomorphism.LogSquared.CoordinateRAM.PointRankPricedRoute
public import Isomorphism.LogSquared.FrameRAM.StrataLayoutReaders

@[expose] public section

/-! # Closing the uniform rank computation with a single inherited space bound -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module
open GI.LogSquared.Positions.Mixed GI.RAM.First.Quartic.LabelScheme
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
namespace StackRead
open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.LogSquared.Positions.Mixed.Chart GI.Vector.Coordinates GI.LogSquared.Models
open PointBoard PointBoard.BranchPlan
attribute [local instance] Atlas.rightModule Atlas.rightTower pointType ambientEq productEq
open scoped GI.LogSquared.Positions.Mixed.Stack

open GI.RAM.ShortRead GI.Position.Equalizer
namespace ProductRead
variable {x : α → PointBoard}

namespace Query
attribute [local instance] base extension
variable {q : α → Query}

open GI.FiniteAlgebra.Transport GI.LogSquared.Positions.Mixed.Passive
open GI.LogSquared.Positions.Mixed.Passive.DualAxis GI.LogSquared.FrameRAM
attribute [local instance] rowBase rowTower

attribute [local instance] Node.restrict GI.LogSquared.FrameRAM.Node.tower Node.coeffAlg Node.coeffTower Node.oppTower

open GI.LogSquared.Positions GI.LogSquared.FrameRAM.Node.Cascade.Dual
open Node.Local PrefixRead Node.Cascade
open ListedPair.Strata ListedPair.Strata.Layout

open GI.Service

theorem fromDescent (main : CFSG) (cv : CoverFacts) (pol : PolarFacts)
    (step : Scope.Descent) (h : Displayed Γ q)
    (hr : ∀ i, limit < (q i).r) (pos : ∀ i, 0 < (q i).node.v.d) :
    Node.Solved Γ (fun i => (q i).node) := by
  obtain ⟨B,E,hb,he,ok⟩ := scopeNum h hr
  let s := fun i => (q i).scope (B i) (E i)
  let y := fun i => (q i).firstPage
  let T := Scope.family s y
  have fm : Formats Γ T := Scope.formats (x := y) (s := s) main cv pol step hb
    (fun _ => rfl) ok (fun a => ⟨_,pageExhibit (F := T) h hr a⟩)
  obtain ⟨n,b,hb'⟩ := fundLevels h hr
  have room := (pageSpace h hr).add (Archive.roomFor_num he)
  exact fm.run (x := y) main (fun _ _ a => areaBound a) room (fun _ => Or.inl rfl)
    (Word.const Γ []) (Or.inl (fun _ => rfl)) (readAlgebra h)
    (fun i => Node.Cascade.firstFits (q i).node (q i).ledger) (fun _ => trivial) pos b hb'

theorem renderDescent (main : CFSG) (cv : CoverFacts) (pol : PolarFacts)
    (step : Scope.Descent) : JobTape.ReadsObserved := by
  apply JobTape.fromInterior
  intro β Δ z h live _ pos _
  exact fromDescent main cv pol step h (fun i => (live i).radius) pos

end Query
end ProductRead
end StackRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
