module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Abelian.Traversal.Tasks

@[expose] public section

/-!
# Local rules of the lower traversal

Every instruction is certified against its own request list. The
stack will restrict the enclosing port to this list at each step.
In particular a hypothetical neighbouring call cannot justify a
question on the current path.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Primitive.Abelian.Traversal

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Faithful GI.Tables GI.Tables.Fixed GI.Tables.Fixed.Radical
open Labelled.Subsets (Place Permit RunsAt)

open GI.RAM.First.Quartic.LabelStack
open GI.RAM.First.Labels (pair readPair writePair)
open Labelled

variable {r : Rates} {a : ℕ}

abbrev Machine (r : Rates) (a : ℕ) := ∀ z : Ground r a, Step z.wide.x.Request

abbrev Port {α : Type} (Γ : Context α) (z : α → Ground r a)
    (l : ∀ i, List (z i).wide.x.Request) :=
  SessionPort.Plain Γ (fun i => (z i).wide.x) (fun i q => q ∈ l i)

def Runs (E : Machine r a) : Prop :=
  ∀ {α : Type} {Γ : Context α} (z : α → Ground r a), Ready Γ z →
    ∀ (x : α → Bits) (j : α → Jump) (l : ∀ i, List (z i).wide.x.Request) (t : α → List Bits),
    (∀ i, E (z i) (x i) (j i) (l i)) → Port Γ z l →
    Word Γ x → Word Γ (fun i => Stack.saved (t i)) →
      Plays Γ (fun i => (l i).flatMap (z i).wide.x.script)
        (fun i => Stack.advance (j i) (t i))

variable {E : Machine r a}

theorem Runs.effective (h : Runs E) {α : Type} {Γ : Context α} {z : α → Ground r a}
    (k : Ready Γ z) {l : ∀ i, List (z i).wide.x.Request} (port : Port Γ z l) :
    Stack.Effective Γ (Q := fun i => (z i).wide.x.Request)
      (fun i => Stack.guard (fun q => q ∈ l i) (E (z i))) (fun i => (z i).wide.x.script) := by
  constructor
  intro β Δ e inc x j w t step
  exact h (z ∘ e) (k.weaken inc) x j w t (fun i => (step i).1)
    ((port.weaken inc).restrict (fun i q => q ∈ w i) (fun i => (step i).2))

universe v

variable {I : Ground r a → Type v}
    {source : ∀ z, I z → Bits} {move : ∀ z, I z → Jump}
    {log : ∀ z, I z → List z.wide.x.Request}

def rule (source : ∀ z, I z → Bits) (move : ∀ z, I z → Jump)
    (log : ∀ z, I z → List z.wide.x.Request) : Machine r a :=
  fun z x j l => ∃ u : I z, x = source z u ∧ j = move z u ∧ l = log z u

theorem run_rule
    (h : ∀ {α : Type} {Γ : Context α} (z : α → Ground r a), Ready Γ z →
      ∀ (u : ∀ i, I (z i)) (t : α → List Bits), Port Γ z (fun i => log (z i) (u i)) →
      Word Γ (fun i => source (z i) (u i)) → Word Γ (fun i => Stack.saved (t i)) →
      Plays Γ (fun i => (log (z i) (u i)).flatMap (z i).wide.x.script)
        (fun i => Stack.advance (move (z i) (u i)) (t i))) :
    Runs (rule source move log) := by
  intro α Γ z k x j l t step
  choose u hx hj hl using step
  rw [funext hx,funext hj,funext hl]
  exact h z k u t


end GI.Quartic.TableRAM.Primitive.Abelian.Traversal

