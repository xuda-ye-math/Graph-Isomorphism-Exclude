module

public import GITheory.LogSquared.Classical.Dual

@[expose] public section

/-!
# From a covered orbit to an invariant spanning family
-/

namespace GI.LogSquared.Classical.Polar
open scoped commutatorElement
open QuadraticMap Multiplicative

variable {G E : Type*} [Group G] [Group E]

open GI.FiniteAlgebra Natural Module Submodule
variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    (ρ : ProjectiveRight K G M) (j : E →* G)

theorem orbit_family [Finite G] (hi : InnerIrreducible ρ j) {x : M} (hx : x ≠ 0)
    {n : ℕ} (hc : Covered (ρ.subspaces.act (K ∙ x)) n) : Nonempty (Family ρ n) := by
  classical
  let _ := Fintype.ofFinite G
  let S := Finset.univ.image (ρ.subspaces.act (K ∙ x))
  have mem (g : G) : ρ.subspaces.act (K ∙ x) g ∈ S :=
    Finset.mem_image_of_mem _ (Finset.mem_univ g)
  have closed : ∀ U ∈ S, ∀ g, ρ.subspaces.act U g ∈ S := by
    intro U hU g
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hU
    rw [← RightAction.act_mul]
    exact mem _
  refine ⟨⟨S,?_,?_,closed,?_⟩⟩
  · obtain ⟨D,hd,hs⟩ := hc
    apply le_trans _ hd
    apply Finset.card_le_card
    intro U hU
    obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp hU
    exact hs g
  · intro U hU
    obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp hU
    refine ⟨ρ.act g x,fun he => hx ((ρ.act g).injective (he.trans (map_zero _).symm)),?_⟩
    change (K ∙ x).map (ρ.act g).toLinearMap = _
    rw [Submodule.map_span,Set.image_singleton]
    rfl
  apply (hi _ ?_).resolve_left
  · intro hz
    have h := mem 1
    rw [RightAction.act_one] at h
    exact hx (span_singleton_eq_bot.mp (le_bot_iff.mp
      ((le_sSup (s := (S : Set (Submodule K M))) h).trans hz.le)))
  intro t
  have h : (sSup (S : Set (Submodule K M))).map (ρ.act (j t)).toLinearMap ≤
      sSup (S : Set (Submodule K M)) := by
    apply Submodule.map_le_iff_le_comap.mpr
    apply sSup_le
    intro U hU
    apply Submodule.map_le_iff_le_comap.mp
    exact le_sSup (s := (S : Set (Submodule K M))) (closed U hU (j t))
  exact fun _ hy => h (Submodule.mem_map_of_mem hy)

end GI.LogSquared.Classical.Polar
