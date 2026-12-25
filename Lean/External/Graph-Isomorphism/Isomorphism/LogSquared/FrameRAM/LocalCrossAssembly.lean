module

public import Isomorphism.LogSquared.FrameRAM.LocalCrossRead
public import Isomorphism.LogSquared.FrameRAM.LocalModelCorrection
public import Isomorphism.LogSquared.FrameRAM.StrataLayoutAssembly

@[expose] public section

/-! # Solving the section equations at displayed active coordinates -/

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

theorem assembly : Board.AssemblyRead Γ (fun i => (z i).board (h.funds.fits i)) := by
  refine ⟨h.boardRead cap,?_⟩
  intro β Δ e k j hj x hx
  dsimp only [board,front,Front.A,Board.adjust,Board.first,Board.fibres,axisCorrection,
    Decomposition.piece,Decomposition.tag] at x hx ⊢
  exact (Listed.chosen (z := fun i => z (e i)) (h.pull k) (j := j) hj).adjust x hx

end Listed
end Cross
end Local

end Node

end GI.LogSquared.FrameRAM
end
