module

public import Isomorphism.LogSquared.LocalRAM.TwinInput
public import GIReduce.Bound.LogSquared.Focused.First
public import Isomorphism.First.Quartic.Ordinary.RowControl.Probe
public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Fold

@[expose] public section

/-!
# The single external table interface used in a focused walk

The calls are indexed by the actual provider and the original response
function. The replay uses the ordered list of physical requests.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.Sweep

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Linked GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

structure Port where
  d : ℕ
  j : Internal d
  F : Frame j
  c : Rules
  w : ℕ
  u : ℕ
  N : ℕ
  work : ℕ
  calls : ℕ
  tables : Focused.TablesAt F c w u N work calls
  f : Inputs F c w u
  script : Limited F c w u → Script

namespace Port
variable (x : Port)

abbrev Program := Dialogue x.F x.c x.w x.u
abbrev log {A : Type} (p : x.Program A) := events p x.f x.script
abbrev output {A : Type} (p : x.Program A) := p.run x.f

theorem log_bind {A B : Type} (p : x.Program A) (q : A → x.Program B) :
    x.log (p.bind q) = x.log p ++ x.log (q (x.output p)) :=
  events_bind _ _ _ _

end Port

variable {α : Type} {Γ : Context α} {x : α → Port}

def TablesPlay (Γ : Context α) (x : α → Port) : Prop :=
  ∀ {β : Type} {Δ : Context β} (e : β → α), Inclusion Γ Δ e →
    ∀ {G : β → Type} [∀ b, Group (G b)] {s : β → ℕ}
      (R : ∀ b, Numbered (x (e b)).d (s b) (G b)) (S : ∀ b, Table.Local.Split (R b))
      (t : ∀ b, GI.Tables.Input (G b))
      (ht : ∀ b, (t b).measure (R b) ≤ (x (e b)).N)
      (h : ∀ b, Labels.Margin (S b) (x (e b)).F (x (e b)).c (x (e b)).w
        (x (e b)).u (x (e b)).N),
      TableLocal.Given Δ R S → Word Δ (fun b => ((t b).packet (R b)).encode) →
      Plays Δ (fun b => (x (e b)).log ((x (e b)).tables (S b) (t b) (ht b) (h b)).body)
        (fun b => QuarticJoined.reply (R b)
          ((x (e b)).output ((x (e b)).tables (S b) (t b) (ht b) (h b)).body))

theorem TablesPlay.pull (h : TablesPlay Γ x) {β : Type} {Δ : Context β}
    (e : β → α) (inc : Inclusion Γ Δ e) : TablesPlay Δ (fun b => x (e b)) := by
  intro γ Θ f sub
  exact h (e ∘ f) ⟨sub.port ∘ inc.port,fun j b => (sub.value _ b).trans (inc.value j (f b))⟩

end GI.LogSquared.Wide.Wire.Sweep
end
