module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Label.Stack.Program
public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Label.Square
public import GIMachine.First.Quartic.LabelStack.Layout
public import Isomorphism.First.Quartic.LabelStack.Rules

@[expose] public section

/-!
# Instructions in a fixed restriction environment

A local computation only needs its input and the stack suffix.
The original packet remains available in the ambient context.
Access to the short port is confined to requests that occur in the
execution of this restriction.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Primitive.Labelled.Interpreter

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.RAM.First.Quartic GI.RAM.First.Quartic.LabelStack
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.RAM.First.Labels
open GI.Faithful GI.Tables GI.Tables.Label

structure Access {α : Type} (Γ : Context α) (p : α → Problem) : Prop extends Known Γ p where
  ambient : Word Γ (fun i => (p i).x.reply (Orbit.start (p i).x.R))

theorem Access.weaken {α β : Type} {Γ : Context α} {p : α → Problem}
    (h : Access Γ p) {Δ : Context β} {e : β → α} (inc : Inclusion Γ Δ e) :
    Access Δ (fun i => p (e i)) :=
  ⟨h.toKnown.weaken inc,h.ambient.pull e inc.port inc.value⟩

abbrev Instructions := ∀ p : Problem, Step p.x.Request

def Ready (E : Instructions) : Prop :=
  ∀ {α : Type} {Γ : Context α} (p : α → Problem), Access Γ p → Live Γ p →
    ∀ (x : α → Bits) (a : α → Jump) (l : ∀ i, List (p i).x.Request) (t : α → List Bits),
    (∀ i, E (p i) (x i) (a i) (l i)) → (∀ i q, q ∈ l i → (p i).active q) →
    Word Γ x → Word Γ (fun i => Stack.saved (t i)) →
      Plays Γ (fun i => (l i).flatMap (p i).x.script)
        (fun i => Stack.advance (a i) (t i))

variable {E F : Instructions}

theorem Ready.effective (h : Ready E) {α : Type} {Γ : Context α} {p : α → Problem}
    (k : Access Γ p) (port : Live Γ p) :
    Stack.Effective Γ (Q := fun i => (p i).x.Request)
      (fun i => Stack.guard (p i).active (E (p i))) (fun i => (p i).x.script) := by
  constructor
  intro β Δ e inc x a l t step
  exact h (p ∘ e) (k.weaken inc) (port.weaken inc) x a l t
    (fun i => (step i).1) (fun i => (step i).2)

universe v

variable {I : Problem → Type v}
    {input : ∀ p, I p → Bits} {action : ∀ p, I p → Jump}
    {log : ∀ p, I p → List p.x.Request}

def rule (input : ∀ p, I p → Bits) (action : ∀ p, I p → Jump)
    (log : ∀ p, I p → List p.x.Request) : Instructions :=
  fun p x a l => ∃ z : I p, x = input p z ∧ a = action p z ∧ l = log p z

theorem ready_rule
    (h : ∀ {α : Type} {Γ : Context α} (p : α → Problem), Access Γ p → Live Γ p →
      ∀ (z : ∀ i, I (p i)) (t : α → List Bits),
      (∀ i q, q ∈ log (p i) (z i) → (p i).active q) →
      Word Γ (fun i => input (p i) (z i)) → Word Γ (fun i => Stack.saved (t i)) →
      Plays Γ (fun i => (log (p i) (z i)).flatMap (p i).x.script)
        (fun i => Stack.advance (action (p i) (z i)) (t i))) :
    Ready (rule input action log) := by
  intro α Γ p k port x a l t step
  choose z hx ha hl using step
  rw [funext hx,funext ha,funext hl]
  exact h p k port z t

def prepare {ι : Type v} (x y : ι → Bits) (E : Instructions) : Instructions :=
  fun p u a l => ∃ i, u = x i ∧ E p (y i) a l

theorem ready_prepare {ι : Type v} {x y : ι → Bits} (g : Transform x y) (h : Ready E) :
    Ready (prepare x y E) := by
  intro α Γ p k port u a l t step active hu ht
  choose i eq good using step
  exact h p k port _ a l t good active (g i (hu.congr eq)) ht

end GI.Quartic.TableRAM.Primitive.Labelled.Interpreter

