module

public import Isomorphism.LogSquared.FrameRAM.LocalCrossJunction
public import Isomorphism.LogSquared.FrameRAM.LocalCrossMate
public import Isomorphism.LogSquared.FrameRAM.StrataLayoutJointChannels

@[expose] public section

/-! # Every projection used at a level comes from its input tables -/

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
open ListedPair.Strata ListedPair.Strata.Layout
variable {z : α → Cross} {d : ∀ i, (z i).Split}
namespace Listed
variable (h : Listed Γ d)
include h
variable (cap : ∀ i, (z i).u ≤ (z i).r * (z i).W)
include cap

theorem joined : Junction.Read Γ (fun i => (z i).junction (d i) (h.funds.fits i)) := by
  refine ⟨h.assembly cap,h.entry.degree,h.basis,?_⟩
  intro β Δ e inc x hx
  exact Listed.mate (z := fun i => z (e i)) (h.pull inc) x hx

end Listed
end Cross
end Local

end Node

end GI.LogSquared.FrameRAM
end
