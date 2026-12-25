module

public import Isomorphism.LogSquared.FrameRAM.LocalCrossLists

@[expose] public section

/-! # Ordering every simple coordinate before identifying repetitions -/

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
variable (c : Cross)

abbrev family (j : c.I) := (c.localAt j).sites
abbrev axes : CoverTable c.names := Letters.join c.sites c.family
abbrev pair (k : c.names) := (c.localAt k.1).block k.2
abbrev deck (k : c.names) := (c.pair k).deck

def classes : Collapse c.names c.L where
  before := c.axes
  send k := ⟨(c.axis k).ker,k,rfl⟩
  onto l := by
    obtain ⟨k,hk⟩ := l.property
    exact ⟨k,Subtype.ext hk⟩

abbrev foremost : c.L ↪ c.names := ⟨c.classes.rep,c.classes.inj⟩

theorem key (j : c.L) : (c.axis (c.foremost j)).ker = j.val :=
  congrArg Subtype.val (c.classes.right j)

variable {z : α → Cross}
namespace Visible
variable (h : Visible Γ z)
include h


theorem lengths : Letters.Lengths Γ (fun i => (z i).sites) (fun i => (z i).family) := by
  refine ⟨h.entry.count,?_⟩
  intro β Δ e inc j hj
  exact ((h.pull inc).parts hj).total

theorem pair {k : ∀ i, (z i).names}
    (hk : Num Γ (fun i => Roster.rank (z i).axes (k i))) :
    Coupled.Visible Γ (fun i => (z i).pair (k i)) := by
  obtain ⟨a,b⟩ := h.lengths.split k hk
  exact (h.parts a).block b

end Visible
end Cross
end Local

end Node

end GI.LogSquared.FrameRAM
end
