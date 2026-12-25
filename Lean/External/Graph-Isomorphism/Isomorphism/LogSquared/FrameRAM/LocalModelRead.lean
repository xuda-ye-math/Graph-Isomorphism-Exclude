module

public import Isomorphism.LogSquared.FrameRAM.LocalModelChosen

@[expose] public section

/-! # The selected natural cover with its multiplication and projection -/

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
open GI.LogSquared.CoreRAM Subgroup
open CoordinatePlay.PointBoard Summand.Slot
namespace Selected
variable {u : α → Choice} (h : Selected Γ u)
include h

theorem ready : MatchPlay.Ready Γ (fun i => (u i).deck) := h

theorem pull {β : Type} {Δ : Formula.Context β} {e : β → α} (inc : Inclusion Γ Δ e) :
    Selected Δ (fun i => u (e i)) :=
  ⟨h.ready.size.weaken inc,Word.weaken h.ready.rows inc⟩

theorem data : ModelPlay.Given Γ (fun i => (u i).pick.1.val) :=
  ModelPlay.parse (MatchPlay.chosen_parameter (y := fun i => (u i).pick) h.ready
    (fun i => (u i).hit))

theorem images : MatchPlay.Items Γ (fun i => (u i).deck)
    (fun i => (u i).right.rows.map (u i).model.cover.project) := by
  apply Word.congr (MatchPlay.scanRows h.ready)
  intro i
  exact congrArg (u i).deck.block (u i).result

theorem count : Num Γ (fun i => (u i).right.rows.length) :=
  h.images.count.congr fun _ => List.length_map _

theorem target (y : ∀ i, (u i).model.cover.G) (hy : Num Γ (fun i => Roster.rank (u i).right (y i))) :
    MatchPlay.Mark Γ (fun i => (u i).deck) (fun i => (u i).model.cover.project (y i)) := by
  apply Word.congr (h.images.get h.ready (fun i => (Roster.position (u i).right (y i)).cast
    (List.length_map _).symm) hy)
  intro i
  exact congrArg (u i).deck.mark (projected (u i).right (u i).model.cover.project (y i))

omit h in
theorem chart (u : Choice) : MatchPlay.scanLaw u.deck = law u.right.rows := by
  rw [MatchPlay.scanLaw,u.hit]
  exact (MatchPlay.coverLaw u.deck u.pick u.correct).symm

theorem rightTest (x y z : ∀ i, (u i).model.cover.G)
    (hx : Num Γ (fun i => Roster.rank (u i).right (x i)))
    (hy : Num Γ (fun i => Roster.rank (u i).right (y i)))
    (hz : Num Γ (fun i => Roster.rank (u i).right (z i))) :
    Num Γ (fun i => bit (x i * y i = z i)) := by
  apply (MatchPlay.lawOfScan h.ready hx hy hz).congr
  intro i
  rw [chart,rankedLaw]

end Selected
end Local

end Node

end GI.LogSquared.FrameRAM
end
