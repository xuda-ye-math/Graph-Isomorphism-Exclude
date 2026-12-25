module

public import GIReduce.Abelian.Preliminary.Centers

@[expose] public section

/-!
# Pulling a test into the right side and recovering all pairs

The last direct test returns the right side restricted to points with
a partner modulo the centers. Its image on the centers quotient solves
the paired lifting problem without another intersection call.
-/

namespace GI.Abelian.Preliminary

open GI.Faithful GI.FiniteAlgebra.Transport

variable {H P : Type*} [Group H] [Group P] (f : H →* P)
    (S T : GeneratorCoset H)

def test (left : GeneratorCoset P) (T : GeneratorCoset H) : Test P :=
  ⟨left,T.project f⟩

theorem pull_right (L : Lifts f (listGroup T.generators)) (left : GeneratorCoset P)
    (a : Option (GeneratorCoset P)) (ha : (test f left T).Correct a) :
    answers (L.pullAnswer T.rep a) = T.solutions ∩ f ⁻¹' left.solutions := by
  change answers a = left.solutions ∩ (T.project f).solutions at ha
  rw [GeneratorCoset.project_correct] at ha
  have ht : answers a ⊆ f '' T.solutions := ha ▸ Set.inter_subset_right
  have h := L.pullAnswer_exact T.rep a ht
  change _ = T.solutions ∩ f ⁻¹' answers a at h
  rw [ha] at h
  refine h.trans ?_
  ext x
  exact ⟨fun hx => ⟨hx.1,hx.2.1⟩,fun hx => ⟨hx.1,hx.2,⟨x,hx.1,rfl⟩⟩⟩

def pairAnswer (a : Lifts f (listGroup S.generators)) (b : Lifts f (listGroup T.generators))
    (answer : Option (GeneratorCoset P)) :=
  answer.map (Paired.liftPair f S T a b)

theorem pair_exact (a : Lifts f (listGroup S.generators)) (b : Lifts f (listGroup T.generators))
    (answer : Option (GeneratorCoset P))
    (h : answers answer = f '' S.solutions ∩ f '' T.solutions) :
    answers (pairAnswer f S T a b answer) = pairedSet f S.solutions T.solutions := by
  cases answer with
  | none =>
    change (∅ : Set P) = _ at h
    exact (Set.eq_empty_of_forall_notMem fun x hx => by
      have h' : f x.1 ∈ f '' S.solutions ∩ f '' T.solutions :=
        ⟨⟨_,hx.1,rfl⟩,⟨_,hx.2.1,hx.2.2.symm⟩⟩
      rw [← h] at h'
      exact h').symm
  | some p =>
    apply Paired.liftPair_exact
    rw [Paired.firstTarget,GeneratorCoset.project_correct,GeneratorCoset.project_correct]
    exact h

def partners (a : Lifts f (listGroup S.generators)) (b : Lifts f (listGroup T.generators))
    (t : Option (GeneratorCoset H)) :=
  pairAnswer f S T a b (t.map (GeneratorCoset.project f))

theorem partners_exact (a : Lifts f (listGroup S.generators)) (b : Lifts f (listGroup T.generators))
    (t : Option (GeneratorCoset H)) (ht : answers t = T.solutions ∩ f ⁻¹' (f '' S.solutions)) :
    answers (partners f S T a b t) = pairedSet f S.solutions T.solutions := by
  apply pair_exact
  have he : answers (t.map (GeneratorCoset.project f)) = f '' answers t := by
    cases t with
    | none => exact (Set.image_empty _).symm
    | some p => exact p.project_correct _
  rw [he,ht]
  ext y
  constructor
  · rintro ⟨x,⟨hx,hs⟩,rfl⟩
    exact ⟨hs,x,hx,rfl⟩
  rintro ⟨hs,x,hx,rfl⟩
  exact ⟨x,⟨hx,hs⟩,rfl⟩

end GI.Abelian.Preliminary
