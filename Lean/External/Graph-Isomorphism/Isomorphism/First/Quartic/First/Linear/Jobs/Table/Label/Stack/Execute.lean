module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Label.Stack.Transfer

@[expose] public section

/-!
# A uniform instruction under an arbitrary stack

Each step can have an arbitrary ordered dialogue on the physical
port. The instruction consumes the current task and the encoded stack.
The leading bit distinguishes a real task from completed padding.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Primitive.Labelled.Stack

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Quartic.LabelStack
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.RAM.First.Labels

namespace Tick

variable {Q : Type} {E : Step Q}

def running : Tick E → Prop
  | .live .. => True
  | .idle _ => False

theorem expose (v : Tick E) (h : v.running) :
    ∃ x a l t, E x a l ∧ v.input = startAt x t ∧ v.output = advance a t ∧ v.log = l := by
  cases v with
  | live x a l t step => exact ⟨x,a,l,t,step,rfl,rfl,rfl⟩
  | idle _ => exact False.elim h

theorem skip (v : Tick E) (h : ¬v.running) : v.input = v.output ∧ v.log = [] := by
  cases v with
  | live => exact False.elim (h trivial)
  | idle _ => exact ⟨rfl,rfl⟩

end Tick

variable {α β : Type} {Γ : Context α} {Q : α → Type}
    {E : ∀ i, Step (Q i)} {display : ∀ i, Q i → Script}

structure Effective (Γ : Context α) {Q : α → Type} (E : ∀ i, Step (Q i))
    (display : ∀ i, Q i → Script) : Prop where
  run : ∀ {β : Type} {Δ : Context β} (e : β → α), Inclusion Γ Δ e →
    ∀ (x : β → Bits) (a : β → Jump) (l : ∀ i, List (Q (e i))) (t : β → List Bits),
    (∀ i, E (e i) (x i) (a i) (l i)) → Word Δ x → Word Δ (fun i => saved (t i)) →
      Plays Δ (fun i => (l i).flatMap (display (e i))) (fun i => advance (a i) (t i))

theorem running (v : ∀ i, Tick (E i)) (h : Word Γ (fun i => (v i).input)) :
    Num Γ (fun i => bit (v i).running) := by
  apply (h.iteTop (Word.bit _ true) (Word.const _ [])).length.congr
  intro i
  cases v i with
  | live => exact (bit_true (by trivial : True)).symm
  | idle _ => exact (bit_false (by simp : ¬False)).symm

theorem Effective.tick (eff : Effective Γ E display) {Δ : Context β} {e : β → α}
    (inc : Inclusion Γ Δ e) (v : ∀ i, Tick (E (e i)))
    (h : Word Δ (fun i => (v i).input)) :
    Plays Δ (fun i => (v i).log.flatMap (display (e i))) (fun i => (v i).output) := by
  apply Plays.cases (running v h)
  · let f := @Subtype.val β (fun i => (v i).running)
    have j : Inclusion Γ (Δ.reindex f) (e ∘ f) := ⟨inc.port,fun k i => inc.value k (f i)⟩
    choose x a l t legal enter leave log using fun i : {i // (v i).running} =>
      (v (f i)).expose i.property
    have hx : Word (Δ.reindex f) (fun i => startAt (x i) (t i)) :=
      (h.reindex f).congr enter
    obtain ⟨input,stack⟩ := unpack hx
    apply (eff.run (e ∘ f) j x a l t legal input stack).congr _ (fun i => (leave i).symm)
    exact fun i => congrArg (List.flatMap (display (e (f i)))) (log i).symm
  · let f := @Subtype.val β (fun i => ¬(v i).running)
    have skip := fun i : {i // ¬(v i).running} => (v (f i)).skip i.property
    apply (Plays.done (h.reindex f)).congr _ (fun i => (skip i).1)
    intro i
    rw [(skip i).2,List.flatMap_nil]

end GI.Quartic.TableRAM.Primitive.Labelled.Stack

