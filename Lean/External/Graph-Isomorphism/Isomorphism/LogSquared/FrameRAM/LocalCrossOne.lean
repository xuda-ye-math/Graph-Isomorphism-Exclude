module

public import Isomorphism.LogSquared.FrameRAM.LocalCrossInput
public import Isomorphism.LogSquared.FrameRAM.LocalCrossCover

@[expose] public section

/-! # Return the complete projection for one translated comparison -/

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

variable {g : α → Control} {N : α → ℕ}
    (u : Nonunit.Visible Γ (fun i => (z i).v.scalarBasis))
    (hn : Num Γ N)
    (access : ∀ i, Board.Warrant ((z i).board (h.funds.fits i))
      (g i) (z i).width (N i) (z i).all)
    (pos : ∀ i, 0 < (z i).v.v.d)
    (thin : ∀ i, (z i).v.Thin)
    (kernel : Comparison.Kernel)

include u hn access pos thin kernel

theorem one (t : ∀ i, (z i).v.H)
    (ht : Scan.Table Γ (fun i => (z i).v.act (t i))) (f : α → Policy) :
    Response Γ g (fun i => (z i).width) f (fun i => (z i).per)
      (fun i => (z i).action)
      (fun i => Response.shifted (z i).group (z i).v.solutions (t i)) := by
  apply (h.joined cap).respond
  have r := kernel (h.input cap t ht u thin) hn access (fun i => (z i).single_bound) pos f
  exact Response.change r (fun i => (z i).original (d i) (h.funds.fits i) (t i))

end Listed
end Cross
end Local

end Node

end GI.LogSquared.FrameRAM
end
