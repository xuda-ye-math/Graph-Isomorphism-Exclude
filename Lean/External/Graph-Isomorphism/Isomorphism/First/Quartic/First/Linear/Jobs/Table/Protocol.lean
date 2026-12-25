module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Reply
public import Isomorphism.First.Quartic.Ordinary.Layers.Compose

@[expose] public section

/-!
# A common physical interface for the two table adapters

A question may be forwarded directly or rebased onto two correlated
actions. Assign a script to each occurrence and require its implementation
only for a question that occurs on this trace. The script carries physical
answers. The table continuation sees the same numbered coset in both cases.
-/

noncomputable section

namespace GI.Quartic.TableRAM

open GI.RAM GI.RAM.Formula GI.RAM.ShortRead GI.Faithful GI.Tables
open GI.Quartic.OrdinaryRAM.Regular.Layers

structure Session where
  d : ℕ
  s : ℕ
  G : Type
  [group : Group G]
  R : Numbered d s G
  t : Tables.Input G
  r : Rates
  f : ∀ q : r.Request R t, q.val.Reply
  script : r.Request R t → Script

attribute [instance] Session.group

namespace Session

variable (x : Session)

abbrev Request := x.r.Request x.R x.t
abbrev Program (A : Type) := Query (fun q : x.Request => q.val.Reply) A
abbrev Plan := x.Program (Answer x.G)
abbrev input := (x.t.packet x.R).encode
abbrev question (w : x.Request) := (Ordinary.Table.request x.R w.val).encode
abbrev response (w : x.Request) :=
  w.val.problem.response (addAuxiliary x.R w.val.extra) (x.f w)
abbrev result (D : x.Plan) := Pullback.reply x.R.action (D.run x.f)
abbrev visible {A : Type} (D : x.Program A) := (D.requests x.f).flatMap x.script
abbrev used {A : Type} (D : x.Program A) (w : x.Request) := w ∈ D.requests x.f
abbrev valid {A : Type} (D : x.Program A) :=
  ∀ w : x.Request, x.used D w → w.val.Good x.s (x.f w)

end Session

variable {α β : Type} {Γ : Context α} {x : α → Session}

/-- The context may be enlarged while indexing an intermediate table.
All original words remain available at their transported addresses. -/
def Handles (Γ : Context α) (x : α → Session)
    (active : ∀ i, (x i).Request → Prop) : Prop :=
  ∀ {β : Type} {Δ : Context β} (e : β → α) (addr : Γ.Key → Δ.Key),
    (∀ j b, Δ.val (addr j) b = Γ.val j (e b)) →
    ∀ w : ∀ i, (x (e i)).Request, (∀ i, active (e i) (w i)) →
      Word Δ (fun i => (x (e i)).question (w i)) →
      Plays Δ (fun i => (x (e i)).script (w i)) (fun i => (x (e i)).response (w i))

def Executes (Γ : Context α) (x : α → Session) (D : ∀ i, (x i).Plan) : Prop :=
  Plays Γ (fun i => (x i).visible (D i)) (fun i => (x i).result (D i))

namespace Handles

variable {active active' : ∀ i, (x i).Request → Prop}

theorem restrict (h : Handles Γ x active)
    (hs : ∀ i q, active' i q → active i q) : Handles Γ x active' :=
  fun e addr he w hw => h e addr he w (fun i => hs (e i) _ (hw i))

theorem pull (h : Handles Γ x active) {Δ : Context β}
    (e : β → α) (addr : Γ.Key → Δ.Key) (he : ∀ j b, Δ.val (addr j) b = Γ.val j (e b)) :
    Handles Δ (fun i => x (e i)) (fun i => active (e i)) := by
  intro γ Λ f r hf w hw
  exact h (e ∘ f) (r ∘ addr) (fun j b => (hf (addr j) b).trans (he j (f b))) w hw

theorem reindex (h : Handles Γ x active) (e : β → α) :
    Handles (Γ.reindex e) (fun i => x (e i)) (fun i => active (e i)) :=
  h.pull e id (fun _ _ => rfl)

theorem ask (h : Handles Γ x active) (w : ∀ i, (x i).Request) (hw : ∀ i, active i (w i))
    (hq : Word Γ (fun i => (x i).question (w i))) :
    Plays Γ (fun i => (x i).script (w i)) (fun i => (x i).response (w i)) :=
  h id id (fun _ _ => rfl) w hw hq

end Handles

end GI.Quartic.TableRAM
