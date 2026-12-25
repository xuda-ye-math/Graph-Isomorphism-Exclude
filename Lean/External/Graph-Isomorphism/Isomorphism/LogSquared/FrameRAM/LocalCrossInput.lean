module

public import Isomorphism.LogSquared.FrameRAM.LocalCrossOrigin
public import Isomorphism.LogSquared.FrameRAM.LocalCrossPrice
public import Isomorphism.LogSquared.FrameRAM.StrataLayoutComparisonContract
public import Isomorphism.LogSquared.FrameRAM.StrataLayoutJointResponse

@[expose] public section

/-! # Read the shifted comparison in the block action using the two projections -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open GI.RAM.First.Quartic.LabelScheme
open scoped _root_.Classical
open GI.LogSquared.Models GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open GI.RAM.ShortRead GI.LogSquared.Positions
namespace Local
open GI.LogSquared.Positions GI.RAM.Auxiliary.SingleExponential
attribute [local instance] Node.restrict Node.tower Node.coeffAlg Node.coeffTower Node.oppTower Node.eqH
open DualAxis GI.Service GI.LogSquared.Wide.Wire
open FrameTree FrameTree.Levels
namespace Cross
open ListedPair.Strata.Layout Cascade Cascade.Dual GI.Position.Batches.Mixed
variable {z : α → Cross} {d : ∀ i, (z i).Split}
namespace Listed
variable (h : Listed Γ d)
include h
variable (cap : ∀ i, (z i).u ≤ (z i).r * (z i).W)
include cap

theorem input (t : ∀ i, (z i).v.H)
    (ht : Scan.Table Γ (fun i => (z i).v.act (t i)))
    (u : Nonunit.Visible Γ (fun i => (z i).v.scalarBasis))
    (thin : ∀ i, (z i).v.Thin) :
    Comparison.Ready Γ (fun i => (z i).origin (d i) (h.funds.fits i) (t i)) := by
  have a := h.joined cap
  have k := h.entry.toData
  have y := k.shiftTarget t (fun _ => 1) ht u.one
  refine ⟨a,⟨k.field,k.n,k.m,a.total,a.basis,k.left,y,?_,?_⟩,u,thin,h.toVisible.massCap⟩
  · intro β Δ e inc g x hg hx
    have p := (a.pull inc).earlier g hg
    exact k.move inc (fun i =>
      (z (e i)).prior (d (e i)) (h.funds.fits (e i)) (g i)) x p hx
  intro β Δ e inc j x hj hx
  exact k.applyCoeff inc j x hj hx

end Listed
end Cross
end Local

end Node

end GI.LogSquared.FrameRAM
end
