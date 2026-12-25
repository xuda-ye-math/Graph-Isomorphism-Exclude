module

public import Isomorphism.LogSquared.CoordinateRAM.PointRankFirstPage
public import Isomorphism.LogSquared.FrameRAM.CascadeDualManual

@[expose] public section

/-! # A single interpreter for all input-dependent heights -/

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
open Node.Local PrefixRead

open GI.Service

theorem fromPages (main : CFSG) (cv : CoverFacts) (pol : PolarFacts)
    (h : Displayed Γ q) (hr : ∀ i, limit < (q i).r) (pos : ∀ i, 0 < (q i).node.v.d)
    {F : α → Page → Prop} (z : Manual Γ F) (base : ∀ i, F i (q i).firstPage)
    {M : α → ℕ} (hm : Num Γ M) (space : ∀ i x, F i x → x.space ≤ M i) :
    Node.Solved Γ (fun i => (q i).node) := by
  obtain ⟨n,b,hb⟩ := fundLevels h hr
  exact Node.Cascade.Dual.run main (z.pages main cv pol) space hm
    (x := fun i => (q i).firstPage) base (Word.const Γ []) (readAlgebra h)
    (fun i => Node.Cascade.firstFits (q i).node (q i).ledger) (fun _ => trivial) pos b hb

theorem renderPages (main : CFSG) (cv : CoverFacts) (pol : PolarFacts)
    (pages : ∀ {β : Type} {Δ : Formula.Context β} (z : β → Query), Displayed Δ z →
      (∀ i, InteriorCase limit (z i)) → (∀ i, 0 < (z i).node.v.d) →
      ∃ F, Manual Δ F ∧ (∀ i, F i (z i).firstPage) ∧
        ∃ M, Num Δ M ∧ ∀ i x, F i x → x.space ≤ M i) :
    JobTape.ReadsObserved := by
  apply JobTape.fromInterior
  intro β Δ z h live _ pos _
  obtain ⟨_,book,hb,_,hm,w⟩ := pages z h live pos
  exact fromPages main cv pol h (fun i => (live i).radius) pos book hb hm w

end Query
end ProductRead
end StackRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
