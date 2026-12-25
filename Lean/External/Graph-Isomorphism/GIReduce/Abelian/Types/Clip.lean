module

public import GIReduce.Abelian.Types.Masking
public import GIReduce.Abelian.Preliminary.Chart
public import GITheory.Abelian.Preliminary.Direct.Clip

@[expose] public section

/-!
# Coordinate restriction without a faithful lift to the cover

Two synchronized lifts may realize the same chart element. The paired
sift needs only one such lift, because the masked image in the denoted
group depends only on the original denoted coordinates.
-/

namespace GI.Abelian.Types.Masking

open GI.Abelian.Preliminary

variable {H I U G Q : Type*} [Group H] [Group U] [Group G] [Group Q]
    {K : I → Type*} [∀ i, Group (K i)] {n : ℕ}
    (j : (I → H) →* U) (φ : U →* Equiv.Perm (Fin n))
    [DecidableEq I] (rows : List I) (s : List H)

def restrict := clip (chartDomain φ.range).ρ (List.finRange n)
  (φ.rangeRestrict.comp j) rows s

theorem clips (hr : ∀ i, i ∈ rows) (hs : listGroup s = ⊤)
    (q : U →* G) (hφ : φ.ker ≤ q.ker) (π : G →* Q)
    (e : π.ker ≃* (∀ i, K i)) (hj : j.range = (π.comp q).ker)
    (T : (I → H) →* π.ker) (hT : ∀ f, (T f).val = q (j f))
    (project : ∀ i, H →* K i) (he : ∀ f i, e (T f) i = project i (f i)) :
    Clips (chartDenote q φ hφ) π e (restrict j φ rows s) := by
  intro b x hx
  have hm : x ∈ (φ.rangeRestrict.comp j).range := by
    obtain ⟨z,rfl⟩ := φ.rangeRestrict_surjective x
    rw [chartDenote_apply] at hx
    obtain ⟨f,rfl⟩ := hj.ge (show z ∈ (π.comp q).ker from hx)
    exact ⟨f,rfl⟩
  obtain ⟨f,hf,hc⟩ := clip_eq (chartDomain φ.range).ρ (List.finRange n)
    (chartDomain φ.range).faithful List.mem_finRange _ rows s hr hs b x hm
  have ht (g : I → H) :
      (T g).val = chartDenote q φ hφ ((φ.rangeRestrict.comp j) g) :=
    (hT g).trans (chartDenote_apply q φ hφ _).symm
  have ho : (⟨chartDenote q φ hφ x,hx⟩ : π.ker) = T f := by
    apply Subtype.ext
    rw [ht,hf]
  refine ⟨T (mask b f),(ht _).trans (congrArg _ hc),?_⟩
  intro i
  rw [ho,he,he]
  change project i (if b i then f i else 1) = _
  split <;> simp_all only [map_one]

end GI.Abelian.Types.Masking
