module

public import GIReduce.Abelian.Types.ChartAnswer

@[expose] public section

/-!
# Pulling back when the chart is faithful on the denoted image

If the permutation and denoted projections have the same kernel,
the chart denominator is trivial. No generator list for the kernel
on the synchronized group is required.
-/

namespace GI.Abelian.Types.ChartAnswer

open GI.Abelian.Preliminary GI.FiniteAlgebra.Transport GI.Service

variable {D U G P X Y : Type*} [Group D] [Group U] [Group G] [Group P]
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (f : D →* U) (φ : U →* P) (s : List D)
    (L : Domain D X) (R : Domain φ.range Y)
    (v : Option (GeneratorCoset φ.range)) (A : ∀ a : Request φ.range, a.Reply)
    (q : U →* G) (hφ : φ.ker = q.ker) (hs : listGroup s = ⊤)

theorem faithful_kernel : (chartDenote q φ hφ.le).ker = ⊥ := by
  rw [chartDenote_ker,← hφ,Subgroup.map_eq_bot_iff,MonoidHom.ker_rangeRestrict]

include hs in
theorem exact_faithful (h : ∀ z, v = some z →
    (chartRequest f φ s z).Good (chartDenote q φ hφ.le) (A (chartRequest f φ s z))) :
    answers (lift f φ s [] L R v A) = (q.comp f) ⁻¹' (chartDenote q φ hφ.le '' answers v) := by
  cases v with
  | none =>
    simp only [lift,Option.bind_none,Option.map_none,answers,GeneratorCoset.interpret,
      CosetAnswer.solutions,Set.image_empty,Set.preimage_empty]
  | some z =>
    let a := chartRequest f φ s z
    have he : chartDenote q φ hφ.le '' answers (A a) =
        (↑(q.comp f).range : Set G) ∩ chartDenote q φ hφ.le '' z.solutions :=
      (h z rfl).trans (chartRequest_target f φ s z q hφ.le hs _ rfl)
    have hi : chartDenote q φ hφ.le '' answers (A a) ⊆
        ((chartDenote q φ hφ.le).comp (φ.rangeRestrict.comp f)).range := by
      rw [chartDenote_comp,he]
      exact Set.inter_subset_left
    have hk : listGroup ([] : List φ.range) = (chartDenote q φ hφ.le).ker := by
      rw [faithful_kernel φ q hφ]
      simp [listGroup]
    refine (pull_answer _ _ _ L R _ hs hk (A a) hi).trans ?_
    rw [chartDenote_comp,he]
    ext g
    exact and_iff_right (show (q.comp f) g ∈ (q.comp f).range from ⟨g,rfl⟩)

end GI.Abelian.Types.ChartAnswer
