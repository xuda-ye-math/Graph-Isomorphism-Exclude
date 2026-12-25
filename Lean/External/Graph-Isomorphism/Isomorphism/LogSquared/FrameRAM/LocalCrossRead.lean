module

public import Isomorphism.LogSquared.FrameRAM.LocalCrossFrontRead
public import Isomorphism.LogSquared.FrameRAM.LocalCrossBoard

@[expose] public section

/-! # All data of a strict child before the choice of its frame -/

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

theorem boardRead (cap : ∀ i, (z i).u ≤ (z i).r * (z i).W) :
    Board.Read Γ (fun i => (z i).board (h.funds.fits i)) :=
  ⟨h.entry.field.prime,h.funds,fun i => (Nat.div_le_self _ _).trans (cap i),
    h.frontRead,h.rearRead⟩

end Listed
end Cross
end Local

end Node

end GI.LogSquared.FrameRAM
end
