module

public import Isomorphism.First.Quartic.First.Linear.Engine.Basic
public import Isomorphism.First.Quartic.First.Linear.Size.Compile
public import Isomorphism.Quartic.Model.Entry

@[expose] public section

/-!
# Ordinary replay formulas on visible data

The first formula needs only the internal presentation. The second
also sees the short frame. The final one uses the positive reply
received from the quotient question.
-/

namespace GI.Quartic.Large.Linear.Engine

open GI.Faithful GI.Faithful.Ordinary GI.RAM GI.RAM.Formula

structure Primitives : Prop where
  attempt : ∀ {α : Type} {Γ : Context α} {x : α → Sample} (e : ℕ), Given Γ x →
    Word Γ (fun i => Linear.attempt (x i).j (x i).hd e)
  quotient : ∀ {α : Type} {Γ : Context α} {x : α → Sample}, Given Γ x →
    ∀ {F : ∀ i, Frame (x i).j}, (∀ i, Entry (F i)) → Word Γ (fun i => shortWord (F i)) →
    Word Γ (fun i => Size.packet (F i) (x i).hd)
  positive : ∀ {α : Type} {Γ : Context α} {x : α → Sample} (e : ℕ), Given Γ x →
    ∀ {F : ∀ i, Frame (x i).j}, (∀ i, Entry (F i)) → Word Γ (fun i => shortWord (F i)) →
    ∀ r : ∀ i, ((F i).question (x i).hd).pureTop.Reply,
      Word Γ (fun i => ((F i).question (x i).hd).pureTop.wireReply (r i)) →
      (∀ i, ((F i).question (x i).hd).pureTop.Good (r i)) →
      Word Γ (fun i => (x i).j.encodeReply ((F i).process (x i).hd e (r i)).1)

end GI.Quartic.Large.Linear.Engine
