module

public import Isomorphism.LogSquared.FrameRAM.LocalModelRead
public import Isomorphism.LogSquared.FrameRAM.SummandSlotLetters

@[expose] public section

/-! # The two central covers of a common simple group -/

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

structure Coupled where
  choice : Choice
  base : Space
  forms : base.DualList
  q : base.G →* choice.deck.G
  onto : Function.Surjective q
  central : q.ker ≤ Subgroup.center base.G

namespace Coupled
variable (u : Coupled)
abbrev deck := u.choice.deck
abbrev model := u.choice.model
abbrev left := u.base.labels
abbrev right := u.choice.right

def D : Passive.Paired u.deck.G u.choice.p u.choice.width where
  H := u.base.G
  elements := u.left
  eq := Classical.typeDecidableEq _
  q := u.q
  onto := u.onto
  central := u.central
  model := u.model

abbrev box := Grid.table u.left u.right
abbrev labels := Subtable.table u.D.position.subtype u.box u.D.position.subtype_injective

theorem inside (x : u.D.H × u.model.cover.G) :
    u.D.q x.1 = u.model.cover.project x.2 ↔ x ∈ Set.range u.D.position.subtype :=
  ⟨fun h => ⟨⟨x,h⟩,rfl⟩,by rintro ⟨y,rfl⟩; exact y.property⟩

structure Visible (Γ : Formula.Context α) (u : α → Coupled) : Prop where
  base : Paired Γ (a := fun i => (u i).base) (fun i => (u i).forms)
  choice : Selected Γ (fun i => (u i).choice)
  image : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ x : ∀ i, (u (e i)).base.G, Label Δ x →
    MatchPlay.Mark Δ (fun i => (u (e i)).deck) (fun i => (u (e i)).q (x i))

namespace Visible
variable {u : α → Coupled} (h : Visible Γ u)
include h

theorem pull {β : Type} {Δ : Formula.Context β} {e : β → α} (inc : Inclusion Γ Δ e) :
    Visible Δ (fun i => u (e i)) := by
  refine ⟨h.base.pull inc,h.choice.pull inc,?_⟩
  intro γ Ξ k r
  exact h.image (Loaded.extend inc r)

theorem extend (n : α → ℕ) : Visible (Γ.bindFin n) (fun z => u z.1) :=
  h.pull (e := Sigma.fst) ⟨some,fun _ _ => rfl⟩

theorem source (x : ∀ i, (u i).D.H) (hx : Num Γ (fun i => Roster.rank (u i).left (x i))) :
    MatchPlay.Mark Γ (fun i => (u i).deck) (fun i => (u i).D.q (x i)) :=
  h.image (Δ := Γ) (e := id) ⟨id,fun _ _ => rfl⟩ x hx
end Visible
end Coupled
end Local

end Node

end GI.LogSquared.FrameRAM
end
