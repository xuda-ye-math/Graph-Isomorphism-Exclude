module

public import Isomorphism.LogSquared.FrameRAM.LocalCrossOne

@[expose] public section

/-! # The plated comparison algorithm and all its gate translates -/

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

theorem solve (hr : ∀ i, (z i).r = (g i).x.r) (hw : ∀ i, (z i).W = (g i).x.W)
    (hp : ∀ i, (z i).b.bitCost = (g i).x.passive) (f : α → Policy) :
    Settled Γ g (fun i => (z i).v) f := by
  apply h.cover hr hw hp
  intro β Δ e inc t ht
  exact (h.pull inc).one (fun i => cap (e i)) (u.weaken inc) (hn.weaken inc)
    (fun i => access (e i)) (fun i => pos (e i)) (fun i => thin (e i)) kernel t ht (f ∘ e)

end Listed
end Cross
end Local

end Node

end GI.LogSquared.FrameRAM
end
