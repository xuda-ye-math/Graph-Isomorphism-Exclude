module

public import GIReduce.Bound.Height.Quotient.Request

@[expose] public section

/-!
# Correlated lifts of the quotient answer

Only one upper request is needed. A negative answer gives emptiness.
A positive answer yields separate lifts in the two input cosets, with
the full correlation of their projections. Compression before lifting
bounds the number of output generators even on malformed answers.
-/

namespace GI.Faithful.Layer.Slice

variable {d : ℕ} {j : Internal d} (L : Slice j.base)
    (hl : j.cover.denominator ≤ L.group) (z : GeneratorCoset j.cover.group)

include hl in
theorem upper_empty (hz : (L.upperRequest hl).Good none) : j.Good none := by
  have he : (∅ : Set j.cover.group) =
      L.cover.project ⁻¹' ((L.cover.project '' j.left.solutions) ∩
        (L.cover.project '' j.right.solutions)) := L.upper_exact hl none hz
  refine ⟨Set.eq_empty_of_forall_notMem (s := j.target) ?_ |>.symm, by simp⟩
  intro g hg
  have hm : g ∈ (∅ : Set j.cover.group) := he.symm ▸
    (show g ∈ L.cover.project ⁻¹' ((L.cover.project '' j.left.solutions) ∩
      (L.cover.project '' j.right.solutions)) from ⟨⟨g,hg.1,rfl⟩,⟨g,hg.2,rfl⟩⟩)
  exact hm

def upperShort : GeneratorCoset j.cover.group := ⟨j.base.domain.reduce z.generators,z.rep⟩

theorem upperShort_exact : (upperShort z).solutions = z.solutions := by
  erw [upperShort, GeneratorCoset.solutions, Service.Domain.reduce_eq]
  rfl

theorem upperShort_bound : (upperShort z).generators.length ≤ j.degree^2 := by
  have h := j.base.domain.reduce_bound z.generators
  rw [Fintype.card_fin] at h
  exact h

def correlation : GeneratorCoset (j.cover.group × j.cover.group) :=
  Adjust.liftPair L.gens j.left j.right (RightAction.ofPerm j.cover.group.subtype)
    (List.finRange j.degree) (upperShort z)

theorem correlation_bound :
    (L.correlation z).generators.length ≤
      j.left.generators.length + j.right.generators.length + 11*j.degree^2 := by
  have h := Adjust.liftPair_length L.gens j.left j.right
    (RightAction.ofPerm j.cover.group.subtype) (List.finRange j.degree)
    (by erw [RightAction.toPerm_ofPerm]; exact j.cover.group.subtype_injective)
    List.mem_finRange (upperShort z)
  rw [List.length_finRange,Fintype.card_fin] at h
  have hg : L.gens.length ≤ j.degree^2 := L.length
  exact h.trans (by linarith! only [hg, upperShort_bound z])

private theorem projected_pair {G H : Type} [Group G] [Group H] (p : G →* H)
    (hp : Function.Surjective p) (a b c : GeneratorCoset G)
    (h : c.solutions = p ⁻¹' ((p '' a.solutions) ∩ (p '' b.solutions))) :
    (c.project p).solutions = (a.project p).solutions ∩ (b.project p).solutions := by
  rw [GeneratorCoset.project_correct,h,Set.image_preimage_eq _ hp,
    GeneratorCoset.project_correct, GeneratorCoset.project_correct]

include hl in
theorem correlation_exact (hz : (L.upperRequest hl).Good (some z)) :
    (L.correlation z).solutions = pairedSet L.cover.project j.left.solutions j.right.solutions := by
  have he : z.solutions = L.cover.project ⁻¹' ((L.cover.project '' j.left.solutions) ∩
      (L.cover.project '' j.right.solutions)) := L.upper_exact hl (some z) hz
  apply Adjust.liftPair_exact L.cover.project L.gens
    (L.generated.trans L.cover.ker_project.symm) j.left j.right _ _
    (by erw [RightAction.toPerm_ofPerm]; exact j.cover.group.subtype_injective)
    List.mem_finRange
  exact projected_pair L.cover.project L.cover.project_surjective j.left j.right _
    ((upperShort_exact z).trans he)

end GI.Faithful.Layer.Slice
