module

public import Isomorphism.LogSquared.CoordinateRAM.PointPrefixDeck

@[expose] public section

/-! # Uniform access to the finite input fields, without prior cache answers -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.ShortRead GI.LogSquared.Positions GI.LogSquared.Positions.Mixed
open GI.Position.Batches GI.Position.Batches.Coupling
open GI.RAM.First.Quartic.Inflation.Affine.Mixed

namespace PrefixRead

variable {β : Type} {Δ : Formula.Context β} {e : β → α} {a : α → Deck}

abbrev FrameWord (Γ : Formula.Context α) (a : α → Deck) (x : ∀ i, (a i).A.Frame) :=
  Word Γ (fun i => (a i).frame (x i))

abbrev MoveWord (Γ : Formula.Context α) (a : α → Deck) (w : ∀ i, (a i).G) :=
  Scan.Table Γ (fun i => (a i).left (w i))

abbrev Fit (a : α → Deck) (x : ∀ i, (a i).A.Frame) :=
  ∀ i, (a i).A.length (x i) ≤ (a i).N

abbrev EligibleMark (Γ : Formula.Context α) (a : α → Deck) (j : ∀ i, Option (a i).I) :=
  Word Γ (fun i => (a i).mark (j i))

structure Commands (Γ : Formula.Context α) (a : α → Deck) : Prop where
  height : ∀ x, FrameWord Γ a x → Fit a x → Num Γ (fun i => (a i).A.length (x i))
  reps : ∀ x, FrameWord Γ a x → Fit a x → ∀ j, EligibleMark Γ a j →
    Archive.Visible Γ (fun i => (a i).image) (fun i => (a i).D.reps (x i) (j i))
  gens : ∀ x, FrameWord Γ a x → Fit a x → ∀ j, EligibleMark Γ a j →
    PermList Γ (fun i => ((a i).D.gens (x i) (j i)).map (a i).left)
  child : ∀ x, FrameWord Γ a x → Fit a x → ∀ j, EligibleMark Γ a j →
    ∀ w, MoveWord Γ a w → (∀ i, w i ∈ (a i).D.reps (x i) (j i)) →
    Word Γ (fun i => Solvable.reply (a i).right ((a i).D.reply (x i) (j i) (w i)))
  member : ∀ x, FrameWord Γ a x → Fit a x → ∀ w, MoveWord Γ a w →
    Num Γ (fun i => bit ((a i).D.member (x i) (w i) = true))
  extend : ∀ x, FrameWord Γ a x → (∀ i, (a i).A.length (x i) < (a i).N) →
    ∀ j : ∀ i, (a i).I, Word Γ (fun i => (a i).site (j i)) →
    Archive.Visible Γ (fun i v => (a i).frame (Prefix.push (a i).A (x i) (j i) v))
      (fun i => (a i).D.letters (j i))

structure Input (Γ : Formula.Context α) (a : α → Deck) : Prop where
  sound : ∀ i, (a i).Sound
  service : Service Γ (fun i => (a i).U) (fun i => (a i).F)
  depth : Num Γ (fun i => (a i).N)
  empty : FrameWord Γ a (fun _ => ([],[]))
  frames : Archive.Visible Γ (fun i => (a i).frame) (fun i => (a i).D.frames)
  indices : Archive.Visible Γ (fun i => (a i).site) (fun i => (a i).D.indices)
  access : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e → Commands Δ (a ∘ e)

namespace Input
variable (h : Input Γ a)
include h

theorem pull (j : Inclusion Γ Δ e) : Input Δ (a ∘ e) where
  sound i := h.sound (e i)
  service := h.service.pull j
  depth := h.depth.weaken j
  empty := Word.weaken h.empty j
  frames := h.frames.pull e j.port j.value
  indices := h.indices.pull e j.port j.value
  access {_} {_} {g} k := h.access (e := e ∘ g)
    ⟨k.port ∘ j.port,fun z i => (k.value (j.port z) i).trans (j.value z (g i))⟩

theorem here : Commands Γ a := h.access (e := id) ⟨id,fun _ _ => rfl⟩

end Input

end PrefixRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
