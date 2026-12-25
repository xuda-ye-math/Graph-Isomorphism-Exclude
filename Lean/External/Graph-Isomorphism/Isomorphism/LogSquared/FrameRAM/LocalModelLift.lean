module

public import Isomorphism.LogSquared.FrameRAM.LocalModelLetters
public import Isomorphism.LogSquared.FrameRAM.LocalCollapseVisible

@[expose] public section

/-! # First preimages in a coupled natural action -/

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
open GI.LogSquared.Wide.Wire GI.Service DualAxis
open GI.Vector.Homogeneous.Split.Atoms GI.Quartic.Large.Linear.Jobs.VectorRAM.Core.Visible
open GI.LogSquared.CoreRAM Subgroup Summand.Slot
namespace Coupled
abbrev fibres (u : Coupled) : Collapse u.D.position u.deck.G :=
  ⟨u.labels,u.D.simple,u.D.simple_onto⟩

namespace Visible
variable {u : α → Coupled} (h : Visible Γ u)
include h

theorem simple (x : ∀ i, (u i).D.position)
    (hx : Num Γ (fun i => Roster.rank (u i).labels (x i))) :
    MatchPlay.Mark Γ (fun i => (u i).deck) (fun i => (u i).D.simple (x i)) :=
  h.source _ (h.parts x hx).1

theorem preimage (x : ∀ i, (u i).deck.G)
    (hx : MatchPlay.Mark Γ (fun i => (u i).deck) x) :
    Num Γ (fun i => Roster.rank (u i).labels ((u i).fibres.rep (x i))) := by
  let n := fun i => (u i).labels.rows.length
  let t := fun (i : α) (j : Fin (n i)) =>
    x i = (u i).fibres.send ((u i).labels.rows.get j)
  have g := h.extend n
  have e := (hx.lift n).eq (g.simple (fun z => (u z.1).labels.rows.get z.2) (numbered _))
    g.choice.ready
  refine firstFin (p := t) h.total e
    (fun i => Roster.position (u i).labels ((u i).fibres.rep (x i))) ?_ ?_
  · intro i
    unfold t
    rw [Roster.retrieve,Collapse.right]
  · intro i j lt p
    have r := (u i).fibres.first ((u i).fibres.before.rows.get j)
    unfold t at p
    rw [← p,Roster.rank_at] at r
    exact lt.not_ge r

end Visible
end Coupled
end Local

end Node

end GI.LogSquared.FrameRAM
end
