module

public import Isomorphism.First.Quartic.Ordinary.Listed.Value

@[expose] public section

/-!
# The listed arm of ordinary replay

The caller checks agreement in the upper quotient. The machine can
then use the marked comparison directly, with no exactness or length
assumption on the incoming generator list.
-/

namespace GI.Quartic.Large.Linear.Engine.Listed

variable {phase : Phase}

open GI.Faithful GI.RAM GI.RAM.Formula GI.RAM.ShortRead

section

variable (x : Sample) (B U : x.Slice) (h : B.group ≤ U.group) (hw : B.width U ≤ (x.threshold phase))
    (z : x.t.Pairs)

theorem absent (hz : z.answer = none) :
    x.t.nextPair B U h (.listed hw) z = ⟨none,z.visits⟩ := by
  rw [TopQuestion.nextPair,hz]

theorem present (a : GeneratorCoset (Pairs.Item x)) (hz : z.answer = some a)
    (ha : x.t.agrees U a) :
    x.t.nextPair B U h (.listed hw) z =
      ⟨(trial x B U h a ha).answer,z.visits+1⟩ := by
  have count : (trial x B U h a ha).visits = 1 := by rw [trial_eq]
  rw [← count,TopQuestion.nextPair,hz]
  simp only [dite_eq_left ha]
  rfl

end

theorem step {α : Type} {Γ : Context α} {x : α → Sample}
    {B U : ∀ i, (x i).Slice} {z : ∀ i, (x i).t.Pairs}
    (hx : Given Γ x phase) (hb : At Γ x B) (hu : At Γ x U) (hz : AtPairs Γ x z)
    (h : ∀ i, (B i).group ≤ (U i).group) (hw : ∀ i, (B i).width (U i) ≤ ((x i).threshold phase))
    (agree : ∀ i a, (z i).answer = some a → (x i).t.agrees (U i) a) :
    AtPairs Γ x (fun i => (x i).t.nextPair (B i) (U i) (h i)
      (Layer.Method.listed (cap := ((x i).threshold phase)) (hw i)) (z i)) := by
  have full := (Pairs.convert x z hx.n).mp hz
  apply (Pairs.convert x _ hx.n).mpr
  refine QuarticProjection.Listed.Parts.top full ?_ ?_
  · intro β e he
    have has (j : β) : ∃ a, (z (e j)).answer = some a := by
      specialize he j
      cases ha : (z (e j)).answer with
      | none => rw [QuarticProjection.Cyclic.pairs,ha] at he; contradiction
      | some a => exact ⟨a,rfl⟩
    choose a ha using has
    let ok := fun j => agree (e j) (a j) (ha j)
    have input : Word (Γ.reindex e)
        (fun j => Pullback.coset (Pairs.action (x (e j))) (a j)) := by
      apply ((full.reindex e).drop (Num.const _ 1)).congr
      intro j
      dsimp only [Function.comp_apply]
      rw [QuarticProjection.Cyclic.pairs,ha]
      rfl
    have out := value (B := fun j => B (e j)) (U := fun j => U (e j))
      (hx.reindex e) (Word.reindex hb e) (Word.reindex hu e)
      (fun j => h (e j)) (fun j => hw (e j)) a ok input
    apply out.congr
    intro j
    rw [present (phase := phase) _ _ _ _ _ _ _ (ha j) (ok j)]
    rfl
  intro β e he
  apply (Word.bit _ false).congr
  intro j
  specialize he j
  cases ha : (z (e j)).answer with
  | none =>
    rw [absent (phase := phase) _ _ _ _ _ _ ha]
    rfl
  | some a => rw [QuarticProjection.Cyclic.pairs,ha] at he; contradiction

end GI.Quartic.Large.Linear.Engine.Listed
