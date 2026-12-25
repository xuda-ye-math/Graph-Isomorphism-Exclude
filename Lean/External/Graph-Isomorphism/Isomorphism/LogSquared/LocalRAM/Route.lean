module

public import Isomorphism.First.Quartic.Ordinary.Layers.Outputs

@[expose] public section

/-!
# Substituting scripts for row calls

A row may consume several replies or none. The post-row continuation
only uses the paired service, so its existing proof works unchanged.
The auxiliary single-row trace is never played.
-/

noncomputable section
set_option autoImplicit false

namespace GI.LogSquared.Feedback.Pass

open GI.Quartic.OrdinaryRAM
open GI.RAM GI.RAM.Formula GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.OrdinaryRAM.Regular.Layers renaming Input → StageInput

variable {α β : Type} {Γ : Formula.Context α} {x : α → StageInput} {b : Bool}

structure Route (x : StageInput) (b : Bool) where
  fee : ℕ
  service : ∀ q : (x.stage b).Job, q.Reply
  trace : (x.stage b).Job → Script

namespace Route

variable {u : StageInput} (r : Route u b)

abbrev path (q : (u.stage b).Dialogue) := q.requests r.service
abbrev calls (q : (u.stage b).Dialogue) := (r.path q).flatMap r.trace
abbrev result (q : (u.stage b).Dialogue) := u.answer (q.run r.service)
abbrev all := (u.stage b).solve r.fee
abbrev display (w : u.Pair) : (u.stage b).Dialogue :=
  .ask (.rows w) ((u.stage b).finish r.fee w)

def shell : Flow u b where
  fee := r.fee
  service := r.service
  trace
    | .rows w => [(u.row b [] w,Regular.Rows.reply (u.stage b) w (r.service (.rows w)))]
    | .upper => r.trace .upper
    | .paired w z => r.trace (.paired w z)
  view := []
  rows _ := rfl

theorem after_row (w : u.Pair) (a : Option (u.Twin b w)) :
    r.shell.calls ((u.stage b).finish r.fee w a) =
      r.calls ((u.stage b).finish r.fee w a) := by
  cases a <;> rfl

end Route

def Played (Γ : Formula.Context α) {x : α → StageInput} (p : ∀ i, Route (x i) b)
    (q : ∀ i, ((x i).stage b).Dialogue) :=
  Plays Γ (fun i => (p i).calls (q i)) (fun i => (p i).result (q i))

structure Handlers (Γ : Formula.Context α) {x : α → StageInput} (p : ∀ i, Route (x i) b)
    (q : ∀ i, ((x i).stage b).Dialogue) : Prop where
  rows : ∀ ⦃β : Type⦄ (f : β → α) (w : ∀ i, (x (f i)).Pair),
    (∀ i, Stage.Job.rows (s := (x (f i)).stage b) (w i) ∈ (p (f i)).path (q (f i))) →
    Word (Γ.reindex f) (fun i => (x (f i)).pair (w i)) →
    Plays (Γ.reindex f) (fun i => (p (f i)).trace (.rows (w i)))
      (fun i => Regular.Rows.reply ((x (f i)).stage b) (w i) ((p (f i)).service (.rows (w i))))
  paired : Secondary Γ (fun i => (p i).shell) q

variable {p : ∀ i, Route (x i) b} {q : ∀ i, ((x i).stage b).Dialogue}

theorem Handlers.restrict (h : Handlers Γ p q) (f : β → α)
    (t : ∀ i, ((x (f i)).stage b).Dialogue)
    (inc : ∀ i a, a ∈ (p (f i)).path (t i) → a ∈ (p (f i)).path (q (f i))) :
    Handlers (Γ.reindex f) (fun i => p (f i)) t := by
  refine ⟨?_,Secondary.restrict (p := fun i => (p i).shell) (q := q) h.paired f t inc⟩
  intro δ g w mem hw
  exact h.rows (f ∘ g) w (fun i => inc (g i) _ (mem i)) hw

theorem Played.same (h : Played Γ p q) {r : ∀ i, ((x i).stage b).Dialogue}
    (eq : ∀ i, q i = r i) : Played Γ p r := by
  rw [← funext eq]
  exact h

theorem Played.absent (he : ∀ i, q i = .done none) : Played Γ p q := by
  rw [funext he]
  exact Plays.done (Word.bit _ false)

end GI.LogSquared.Feedback.Pass
end
