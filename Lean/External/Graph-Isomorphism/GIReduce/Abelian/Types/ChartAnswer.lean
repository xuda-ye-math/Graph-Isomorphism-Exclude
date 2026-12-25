module

public import GIReduce.Abelian.Preliminary.Request

@[expose] public section

/-!
# Pull a preliminary reply directly back to the original source

A preliminary request is made only for a nonempty right coset.
The reply is interpreted after passage to the denoted group. One
paired sift suffices to recover the full preimage in the old domain.
-/

namespace GI.Abelian.Types.ChartAnswer

open GI.Abelian.Preliminary GI.FiniteAlgebra.Transport GI.Service

variable {D U G P X Y : Type*} [Group D] [Group U] [Group G] [Group P]
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (f : D →* U) (φ : U →* P) (s : List D) (r : List U)
    (L : Domain D X) (R : Domain φ.range Y)
    (v : Option (GeneratorCoset φ.range)) (A : ∀ a : Request φ.range, a.Reply)

def lift : Option (GeneratorCoset D) :=
  let b := v.bind fun z => A (chartRequest f φ s z)
  b.map (pullCoset (φ.rangeRestrict.comp f) s (r.map φ.rangeRestrict) L R)

theorem length (n : ℕ)
    (h : ∀ z, v = some z → ∀ b, A (chartRequest f φ s z) = some b → b.generators.length ≤ n)
    (c : GeneratorCoset D) (hc : lift f φ s r L R v A = some c) :
    c.generators.length ≤ n + (s.length + r.length + (Fintype.card Y + Fintype.card X) *
      (Fintype.card X + Fintype.card Y)) := by
  obtain ⟨b,hb,rfl⟩ := Option.map_eq_some_iff.mp hc
  obtain ⟨z,hz,hb⟩ := Option.bind_eq_some_iff.mp hb
  refine (pull_length _ _ _ L R b).trans ?_
  rw [List.length_map]
  exact Nat.add_le_add_right (h z hz b hb) _

variable (q : U →* G) (hφ : φ.ker ≤ q.ker) (hs : listGroup s = ⊤) (hr : listGroup r = q.ker)

include hs hr in
theorem exact (h : ∀ z, v = some z →
    (chartRequest f φ s z).Good (chartDenote q φ hφ) (A (chartRequest f φ s z))) :
    answers (lift f φ s r L R v A) = (q.comp f) ⁻¹' (chartDenote q φ hφ '' answers v) := by
  cases v with
  | none =>
    simp only [lift,Option.bind_none,Option.map_none,answers,GeneratorCoset.interpret,
      CosetAnswer.solutions,Set.image_empty,Set.preimage_empty]
  | some z =>
    let a := chartRequest f φ s z
    have he : chartDenote q φ hφ '' answers (A a) =
        (↑(q.comp f).range : Set G) ∩ chartDenote q φ hφ '' z.solutions :=
      (h z rfl).trans (chartRequest_target f φ s z q hφ hs _ rfl)
    have hi : chartDenote q φ hφ '' answers (A a) ⊆
        ((chartDenote q φ hφ).comp (φ.rangeRestrict.comp f)).range := by
      rw [chartDenote_comp,he]
      exact Set.inter_subset_left
    have hk : listGroup (r.map φ.rangeRestrict) = (chartDenote q φ hφ).ker := by
      rw [listGroup_map,hr,chartDenote_ker]
    refine (pull_answer _ _ _ L R _ hs hk (A a) hi).trans ?_
    rw [chartDenote_comp,he]
    ext g
    exact and_iff_right (show (q.comp f) g ∈ (q.comp f).range from ⟨g,rfl⟩)

end GI.Abelian.Types.ChartAnswer
