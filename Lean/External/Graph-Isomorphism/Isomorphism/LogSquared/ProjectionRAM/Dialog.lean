module

public import Isomorphism.LogSquared.ProjectionRAM.Read
public import Isomorphism.LogSquared.ProjectionRAM.Lift

@[expose] public section

/-! # Compiling a one-position script against a single charged child program -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.ProjectionRAM
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.Quartic.Large.Linear GI.LogSquared.CoreRAM
variable {α : Type} {Γ : Formula.Context α} {d n : α → ℕ}
    {t : ∀ i, TopQuestion (d i)}

open GI.LogSquared.Feedback GI.LogSquared.Wide
open GI.Faithful.Ordinary GI.RAM.First.Labels
open GI.RAM.ShortRead.Second (project answer)
variable {k j w : ℕ}

open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Faithful.Layer
open GI.RAM.QuarticProjection
variable {q : α → One j}

structure Transcript (x : One j) where
  reply : x.x.t.Reply
  correct : x.x.t.Exact reply
  log : Script

namespace Transcript
variable {x : One j}

def deck (r : Transcript x) : Deck :=
  ⟨x.x.d,x.body,r.log,x.output r.reply⟩

variable (r : ∀ x : One j, Transcript x)

def Visible : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} (z : β → One j), One.Reads Δ z →
    Plays Δ (fun i => (r (z i)).log) (fun i => (z i).output (r (z i)).reply)

theorem available (h : Visible r) : Deck.Available (fun z => ∃ x, (r x).deck = z) := by
  intro β Δ z hz hw
  choose p hp using hz
  have e : z = fun i => (r (p i)).deck := funext fun i => (hp i).symm
  subst z
  exact h p (One.read hw)

theorem solver (h : Visible r)
    (count : Paid One.N (fun x => x.x.d) (fun x => (r x).log.length))
    {m n : One j → ℕ} {child : Program}
    (size : Paid One.N (fun x => x.x.d) m)
    (price : Paid One.N (fun x => x.x.d) n)
    (bound : ∀ x, ∀ z ∈ (r x).log, z.1.length ≤ m x)
    (run : ∀ x, (r x).deck.children child k (n x)) :
    Nonempty (Solver j k) := by
  let X := fun x => (r x).deck
  have log := tape_bound (X := X) count size price bound run
  obtain ⟨p,a,b,exec⟩ := Feedback.install (ok := fun z => ∃ x, (r x).deck = z) (X := X) (available r h)
    (fun x => ⟨x,rfl⟩) (One.raw j) log price run
  exact ⟨p,a,b,fun x => (r x).reply,fun x => (r x).correct,exec⟩

end Transcript

end GI.LogSquared.ProjectionRAM
end
