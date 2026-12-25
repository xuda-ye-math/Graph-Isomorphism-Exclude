module

public import Isomorphism.LogSquared.FrameRAM.TrailRestore
public import Isomorphism.LogSquared.FrameRAM.TrailWire
public import Isomorphism.LogSquared.StackRAM.Replay

@[expose] public section

/-! # Uniform local programs with hidden mathematical replies -/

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
open GI.RAM.Quartic.Aligned.Common GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
namespace Cascade
/-- Only the argument is passed to the machine. -/
structure Ticket where
  arg : Bits
  post : Set Bits
  possible : post.Nonempty
  fee : ℕ

abbrev Policy := ∀ t : Ticket, {w // w ∈ t.post}

variable (f : Policy) (t : Ticket)
abbrev answer := (f t).val
abbrev tag := (true :: t.arg,answer f t)
abbrev dialogue (f : Policy) (l : List Ticket) : Script := l.map (tag f)
abbrev debit (l : List Ticket) := (l.map Ticket.fee).sum

def Safe (V : Ticket → Prop) (M : ℕ) (t : Ticket) (l : List Ticket) (y : Bits) : Prop :=
  t.arg.length ≤ M ∧ y.length ≤ M ∧ y ∈ t.post ∧
    (∀ u ∈ l, V u) ∧ 1 + debit l ≤ t.fee

/-- The interruption law must hold with arbitrary extra ports. -/
def Stage (Γ : Formula.Context α) (s : α → Script) (y : α → Bits) : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    Plays Δ (s ∘ e) (y ∘ e)

variable {s : α → Script} {y : α → Bits}

theorem Stage.pull (h : Stage Γ s y) {β : Type} {Δ : Formula.Context β} {e : β → α}
    (j : Inclusion Γ Δ e) : Stage Δ (s ∘ e) (y ∘ e) := by
  intro γ Ω k u
  exact h (e := e ∘ k) ⟨u.port ∘ j.port,fun t i =>
    (u.value (j.port t) i).trans (j.value t (k i))⟩

theorem done (h : Word Γ y) : Stage Γ (fun _ => []) y :=
  fun j => Plays.done (h.weaken j)

theorem finish (h : Stage Γ s y) {z : α → Bits}
    (last : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
      Word Δ (y ∘ e) → Word Δ (z ∘ e)) : Stage Γ s z := by
  intro β Δ e inc
  apply (h inc).finish
  intro γ k u
  exact last (Δ := Δ.reindex k) (e := e ∘ k) ⟨inc.port,fun t i => inc.value t (k i)⟩ u

theorem closed (h : Plays Γ (fun _ => []) y) : Word Γ y := by
  have w := h id (fun _ => Served.endOf []) (Word.const _ [])
  apply (Fields.first_word (w.drop (Num.const Γ 1))).congr
  exact fun i => Fields.first_frame (y i) []
end Cascade

end Node

end GI.LogSquared.FrameRAM
end
