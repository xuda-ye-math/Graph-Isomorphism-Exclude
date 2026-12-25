module

public import GIReduce.Abelian.Types.Ordinary.Quartic.Direct

@[expose] public section

/-!
# The first test of a direct preliminary transcript

The schedule identifies the matching query on all transcripts,
including those with invalid intermediate replies.
-/

noncomputable section

namespace GI.Abelian.Preliminary.Cover.Chart

open GI.Faithful

variable {H : Type} {Q I : Type*} [Group H] [Group Q] [DecidableEq H] [DecidableEq I]
    {n : ℕ} (C : Chart H Q I n) (r : Request H) (M : Lifts C.top r.left)

def matchedInput : GeneratorCoset H :=
  input r C.top M C.clip (C.computed.action C) C.view C.rows

def firstTest : Test H := question (C.computed.action C) (C.matchedInput r M) r.second

omit [Group H] [DecidableEq H] in
private theorem only_first {x z : Test H} {l : List (Stage H H H)}
    (hs : Stage.Schedule (.matching x :: l)) (hz : .matching z ∈ .matching x :: l) :
    z = x := by
  cases hs <;> simpa using hz

theorem first_occurs (f : ∀ s : Stage H H H, s.Reply) (z : Test H)
    (hz : .matching z ∈ (C.transcript r M).requests f) :
    C.selected = true ∧ z = C.firstTest r M := by
  have hs := (C.schedule C.computed r M f).1
  rw [transcript,run] at hz
  rw [run] at hs
  split at hz
  · rename_i h
    rw [ite_eq_left h] at hs
    rw [script,Linked.dialogue,Query.requests] at hs hz
    exact ⟨h,only_first hs hz⟩
  change Stage.matching z ∈ [Stage.ordinary ⟨firstCopy r,r.second⟩] at hz
  simp at hz

end GI.Abelian.Preliminary.Cover.Chart
