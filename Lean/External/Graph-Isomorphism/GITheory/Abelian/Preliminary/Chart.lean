module

public import GITheory.Abelian.Preliminary.Input

@[expose] public section

/-!
# Denotation of a synchronized permutation chart

Only a chart kernel contained in the invisible kernel is required. The
simultaneous side need not contain all invisible elements of the chart.
Restoring the answer via the simultaneous domain keeps its correlations.
-/

namespace GI.Abelian.Preliminary

variable {D U G P : Type*} [Group D] [Group U] [Group G] [Group P]
  (f : D →* U) (q : U →* G) (φ : U →* P) (hφ : φ.ker ≤ q.ker)

noncomputable def chartDenote : φ.range →* G :=
  (QuotientGroup.lift φ.ker q hφ).comp
    (QuotientGroup.quotientKerEquivRange φ).symm.toMonoidHom

theorem chartDenote_apply (u : U) :
    chartDenote q φ hφ (φ.rangeRestrict u) = q u := by
  let e := QuotientGroup.quotientKerEquivRange φ
  change QuotientGroup.lift φ.ker q hφ (e.symm (e (QuotientGroup.mk u))) = q u
  rw [e.symm_apply_apply]
  rfl

theorem chartDenote_ker :
    (chartDenote q φ hφ).ker = q.ker.map φ.rangeRestrict := by
  ext y
  obtain ⟨u,rfl⟩ := φ.rangeRestrict_surjective y
  rw [MonoidHom.mem_ker,chartDenote_apply]
  constructor
  · intro h
    exact ⟨u,h,rfl⟩
  rintro ⟨v,hv,he⟩
  rw [← chartDenote_apply q φ hφ,← he,chartDenote_apply]
  exact hv

theorem chartDenote_comp :
    (chartDenote q φ hφ).comp (φ.rangeRestrict.comp f) = q.comp f :=
  MonoidHom.ext fun x => chartDenote_apply q φ hφ (f x)

theorem chartDenote_full (S : Set G) :
    φ.range.subtype '' ((chartDenote q φ hφ) ⁻¹' S) = φ '' (q ⁻¹' S) := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨u,rfl⟩ := φ.rangeRestrict_surjective y
    exact ⟨u,by simpa only [Set.mem_preimage,chartDenote_apply] using hy,rfl⟩
  rintro ⟨u,hu,rfl⟩
  exact ⟨φ.rangeRestrict u,by simpa only [Set.mem_preimage,chartDenote_apply] using hu,rfl⟩

include hφ in
theorem chart_intersection (S : Set G) :
    (φ.comp f) '' ((q.comp f) ⁻¹' (↑(q.comp f).range ∩ S)) =
      (↑(φ.comp f).range : Set P) ∩ φ '' (q ⁻¹' S) := by
  ext x
  constructor
  · rintro ⟨g,hg,rfl⟩
    exact ⟨⟨g,rfl⟩,f g,hg.2,rfl⟩
  rintro ⟨⟨g,rfl⟩,u,hu,he⟩
  have he' : q u = q (f g) := q.eq_iff.mpr (hφ (φ.eq_iff.mp he))
  exact ⟨g,⟨⟨g,rfl⟩,he' ▸ (show q u ∈ S from hu)⟩,rfl⟩

end GI.Abelian.Preliminary
