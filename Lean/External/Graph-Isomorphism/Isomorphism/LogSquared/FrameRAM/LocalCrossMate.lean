module

public import Isomorphism.LogSquared.FrameRAM.LocalCrossAssembly

@[expose] public section

/-! # First lifts of the simple images together with the inherited passive word -/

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

theorem mate (x : ∀ i, (z i).group)
    (hx : Scan.Table Γ (fun i => (z i).action (x i))) :
    Board.Labelled Γ (q := fun i => (z i).board (h.funds.fits i))
      (fun i => ((z i).board (h.funds.fits i)).choose ((z i).quotient (x i))) := by
  constructor
  · exact h.rearCodes x hx
  intro β Δ e inc j hj
  have m := Listed.chosen (z := fun i => z (e i)) (h.pull inc) (j := j) hj
  have s := Listed.value (z := fun i => z (e i)) (h.pull inc) (j := j) hj
    (fun i => x (e i)) (Word.weaken hx inc)
  have a := m.preimage (fun i => (z (e i)).axis ((z (e i)).foremost (j i)) (x (e i))) s
  dsimp only [Board.choose,board,front,Board.first,Board.fibres,
    Decomposition.piece,Decomposition.tag] at *
  exact a

end Listed
end Cross
end Local

end Node

end GI.LogSquared.FrameRAM
end
