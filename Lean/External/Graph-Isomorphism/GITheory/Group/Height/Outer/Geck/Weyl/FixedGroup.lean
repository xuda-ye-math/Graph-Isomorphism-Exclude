module

public import GITheory.Group.Geck.Fixed
public import GITheory.Group.Height.Outer.Geck.Weights.Basic

@[expose] public section

/-!
# The fixed subgroup as a matrix subgroup

Use the inclusion of the generated group into the full linear group
to view the fixed subgroup and the root subgroups in a common ambient
group. This realization is canonically isomorphic to the original one.
-/

noncomputable section
namespace GI.Geck.Bruhat

open RootPairing
open scoped Classical

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}
  [Fintype ι] [P.IsReduced] {b : P.Base} {K : Type*} [Field K] {j : ι}

variable [Finite K] (D : Diagram b) (τ : RingAut K)

def fixedGroup : Subgroup (Rep b K) :=
  (D.subgroup τ).map (group b K).subtype

theorem mem_fixedGroup (g : Rep b K) :
    g ∈ fixedGroup D τ ↔ ∃ hg : g ∈ group b K, D.twist τ ⟨g,hg⟩ = ⟨g,hg⟩ := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨x.property,hx⟩
  rintro ⟨hg,he⟩
  exact ⟨⟨g,hg⟩,he,rfl⟩

theorem mem_fixedGroup_iff {g : Rep b K} (hg : g ∈ group b K) :
    g ∈ fixedGroup D τ ↔ D.twist τ ⟨g,hg⟩ = ⟨g,hg⟩ := by
  rw [mem_fixedGroup]
  exact ⟨fun h => h.choose_spec,fun he => ⟨hg,he⟩⟩

theorem fixedGroup_le : fixedGroup D τ ≤ group b K := fun g hg =>
  ((mem_fixedGroup D τ g).mp hg).choose

theorem fixedGroup_val (g : group b K) :
    g.val ∈ fixedGroup D τ ↔ D.twist τ g = g :=
  mem_fixedGroup_iff D τ g.property

def fixedGroupEquiv : D.subgroup τ ≃* fixedGroup D τ :=
  (D.subgroup τ).equivMapOfInjective (group b K).subtype (group b K).subtype_injective

theorem fixedGroupEquiv_val (g : D.subgroup τ) : (fixedGroupEquiv D τ g).val = g.val.val :=
  rfl

end GI.Geck.Bruhat
end
