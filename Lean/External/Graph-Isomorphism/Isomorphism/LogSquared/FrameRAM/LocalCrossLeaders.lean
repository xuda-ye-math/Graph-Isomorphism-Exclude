module

public import Isomorphism.LogSquared.FrameRAM.LocalCrossKernels
public import Isomorphism.LogSquared.FrameRAM.LocalModelLetters

@[expose] public section

/-! # First representatives and their natural actions in the product chart -/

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
abbrev order (c : Cross) := c.classes.after
abbrev chosen (c : Cross) (j : c.L) := c.pair (c.foremost j)

variable {z : α → Cross} {d : ∀ i, (z i).Split}
namespace Listed
variable (h : Listed Γ d)
include h

theorem count : Num Γ (fun i => (z i).order.rows.length) :=
  h.classes.length

variable {j : ∀ i, (z i).L} (hj : Num Γ (fun i => Roster.rank (z i).order (j i)))
include hj

theorem representative : Num Γ (fun i => Roster.rank (z i).axes ((z i).foremost (j i))) :=
  h.classes.ascend j hj

theorem chosen : Coupled.Visible Γ (fun i => (z i).chosen (j i)) :=
  h.pair (k := fun i => (z i).foremost (j i)) (h.representative hj)

theorem value (x : ∀ i, (z i).group)
    (hx : Scan.Table Γ (fun i => (z i).v.act (x i).val)) :
    MatchPlay.Mark Γ (fun i => ((z i).chosen (j i)).deck)
      (fun i => (z i).axis ((z i).foremost (j i)) (x i)) :=
  h.axis (k := fun i => (z i).foremost (j i)) (h.representative hj) x hx

end Listed
end Cross
end Local

end Node

end GI.LogSquared.FrameRAM
end
