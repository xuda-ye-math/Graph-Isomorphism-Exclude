module

public import Isomorphism.LogSquared.CoreRAM.Block
public import Isomorphism.First.Quartic.Ordinary.Layers.Event
public import GIMachine.First.Quartic.LabelStack.Queue

@[expose] public section

/-!
# Next event from the original input and the observed reply tape

A positive flag suspends the caller. The following frame saves exactly
the data needed for a resumption. The child receives the same degree
as the parent and its own payload. A negative flag ends the loop.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Feedback

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Labels
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.CoreRAM

structure Deck where
  d : ℕ
  body : Bits
  log : Script
  answer : Bits

namespace Deck

variable (x : Deck)

def input := expanded x.d x.body
def saved (pre : Script) := pair x.input (tape pre)

def emit (pre : Script) : Script → Bits
  | [] => false :: x.answer
  | (q,_) :: _ => true :: (Driver.frame (x.saved pre) ++ header x.d q)

structure Cut (ok : Deck → Prop) where
  deck : Deck
  valid : ok deck
  pre : Script
  rem : Script
  split : pre ++ rem = deck.log

def Available (ok : Deck → Prop) : Prop :=
  ∀ {α : Type} {Γ : Formula.Context α} (z : α → Deck), (∀ i, ok (z i)) →
    Word Γ (fun i => (z i).input) →
    Plays Γ (fun i => (z i).log) (fun i => (z i).answer)

variable {ok : Deck → Prop}

theorem turn (h : Available ok) :
    Transform (fun c : Cut ok => c.deck.saved c.pre)
      (fun c => c.deck.emit c.pre c.rem) := by
  intro α Γ c hw
  obtain ⟨packet,history⟩ := readPair hw
  have step := (h (fun i => (c i).deck) (fun i => (c i).valid) packet).next
    (fun i => (c i).pre) (fun i => (c i).rem) (fun i => (c i).split) history
  unfold input expanded header at packet
  have degree := (readNat (readNat packet).2).1
  have ask := (Word.bit Γ true).append (writePair hw
    (degree.put.append (step.drop (Num.const Γ 1))))
  apply (step.iteTop ask step).congr
  intro i
  dsimp only
  cases (c i).rem with
  | nil => rfl
  | cons z l =>
    rcases z with ⟨q,r⟩
    simp only [event,List.headD_cons,ite_true,List.drop_succ_cons,List.drop_zero,emit,
      Driver.frame_word, List.cons_append,List.nil_append, pair, Labels.frame,header]

end Deck

end GI.LogSquared.Feedback
end
