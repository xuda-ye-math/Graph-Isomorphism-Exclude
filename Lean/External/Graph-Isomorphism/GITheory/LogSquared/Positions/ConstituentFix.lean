module

public import GITheory.LogSquared.Positions.Constituent

@[expose] public section

/-!
# One nonzero fixed vector forces preservation of the constituent
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.FiniteAlgebra Module

namespace Test
variable {E V T : Type} [Field E] [AddCommGroup V] [Module E V] [Group T]
    {J : Subgroup (V ≃ₗ[E] V)} {n : ℕ}
variable {N : Subgroup J} {U : Submodule E V} (h : Constituent N U)
include h

theorem Constituent.maps [N.Normal] {v : V} (hv : v ∈ U) (hne : v ≠ 0)
    (g : J) (hg : g.val v = v) : ∀ x ∈ U, g.val x ∈ U := by
  let D := U ⊓ U.comap g.val.toLinearMap
  have hd : D ≠ ⊥ := by
    have hv' : v ∈ D := ⟨hv,show g.val v ∈ U by rwa [hg]⟩
    exact fun he => hne (he.le hv')
  have hs : StableFor N D := by
    rintro a ha x ⟨hx,hx'⟩
    refine ⟨h.stable a ha x hx,?_⟩
    have hy := h.stable _ (‹N.Normal›.conj_mem a ha g) (g.val x) hx'
    change g.val (a.val (g.val.symm (g.val x))) ∈ U at hy
    rwa [LinearEquiv.symm_apply_apply] at hy
  exact fun x hx => (h.minimal D inf_le_left hd hs hx).2

theorem Constituent.fixes [N.Normal] {v : V} (hv : v ∈ U) (hne : v ≠ 0)
    (g : J) (hg : g.val v = v) : g ∈ preserver U := by
  intro x
  refine ⟨fun hx => ?_,h.maps hv hne g hg x⟩
  have e : g.val.symm (g.val x) ∈ U :=
    h.maps hv hne g⁻¹ (g.val.symm_apply_eq.mpr hg.symm) _ hx
  rwa [LinearEquiv.symm_apply_apply] at e

theorem Constituent.irreducible :
    Linear.Irreducible (onSpace (J := J) U) := by
  refine ⟨Submodule.nontrivial_iff_ne_bot.mpr h.nonzero,?_⟩
  intro W hw
  by_cases hb : W = ⊥
  · exact Or.inl hb
  right
  let D := W.map U.subtype
  have hd : D ≠ ⊥ := by
    intro he
    apply hb
    apply W.eq_bot_iff.mpr
    intro x hx
    exact Subtype.ext (show x.val ∈ (⊥ : Submodule E V) from
      he.le (show x.val ∈ D from ⟨x,hx,rfl⟩))
  have hs : StableFor N D := by
    rintro a ha _ ⟨x,hx,rfl⟩
    let g : preserver U := ⟨a,stable_le N U h.stable ha⟩
    exact ⟨_,hw g x hx,rfl⟩
  have hle : D ≤ U := by rintro _ ⟨x,_,rfl⟩; exact x.property
  apply Submodule.eq_top_iff'.mpr
  intro x
  obtain ⟨y,hy,e⟩ := h.minimal D hle hd hs x.property
  exact U.subtype_injective (show U.subtype y = U.subtype x from e) ▸ hy

end Test

end GI.LogSquared.Positions
end

