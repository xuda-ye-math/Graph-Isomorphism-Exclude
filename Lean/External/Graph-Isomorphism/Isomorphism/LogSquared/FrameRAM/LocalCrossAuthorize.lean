module

public import Isomorphism.LogSquared.FrameRAM.LocalCrossDemand
public import Isomorphism.LogSquared.FrameRAM.LocalCrossBoard

@[expose] public section

/-! # The total budget covers every comparison in the translated family -/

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
open GI.Service Support
variable {g : α → Control} {N : α → ℕ}
  {a : α → Node} {j : ∀ i, Trail (g i).root.a (a i)} {p : ∀ i, (a i).Model}
  {d : stock g a} (h : Retained Γ g a j p d)
  (main : CFSG) (cv : CoverFacts) (pro : ∀ i, Scope.Supply (g i) (N i))
  (gap : ∀ i, (a i).StrictInput)

theorem authorised (big : ∀ i, 130*(g i).x.W < (a i).v.active) (i : α) :
    let z := request h main cv pro gap i
    Board.Warrant (z.board (h.funds.fits i)) (g i) z.width (N i) (2 * z.limit * z.v.v.d) := by
  let c := request h main cv pro gap i
  have hi := (big i).trans_le (active_mono (j i))
  have u := (pro i).authorize hi (c.board (h.funds.fits i)) rfl rfl (j i).prime rfl
    c.width c.next_width c.data.sum
  exact u.mono (Nat.mul_le_mul_left _ ((h.fits i).bounded.height.trans (pro i).size))
end Cross
end Local

end Node

end GI.LogSquared.FrameRAM
end
