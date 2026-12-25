module

public import GITheory.Vector.Affine.Principal

@[expose] public section

/-!
# Constituents of a finite linear action

All subspaces live in the same ambient space. A constituent here
means a simple invariant subspace. Semisimplicity asks that the
sum of those subspaces be the full space.
-/

namespace GI.Vector.Affine

open GI.FiniteAlgebra

variable {F G V W : Type*} [Field F] [Group G] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] (ρ : LinearRight F G V)
    (H : Subgroup G)

def StableOn (U : Submodule F V) : Prop :=
  ∀ g ∈ H, ∀ v ∈ U, ρ.act g v ∈ U

structure Constituent (U : Submodule F V) : Prop where
  stable : StableOn ρ H U
  nonzero : U ≠ ⊥
  minimal : ∀ T, StableOn ρ H T → T ≤ U → T = ⊥ ∨ T = U

def Semisimple : Prop :=
  ∀ T : Submodule F V, (∀ U, Constituent ρ H U → U ≤ T) → T = ⊤

variable {ρ H} {U T : Submodule F V}

theorem StableOn.mono (h : StableOn ρ H U) {J : Subgroup G} (hj : J ≤ H) : StableOn ρ J U :=
  fun g hg => h g (hj hg)

theorem StableOn.inf (hu : StableOn ρ H U) (ht : StableOn ρ H T) : StableOn ρ H (U ⊓ T) :=
  fun g hg v hv => ⟨hu g hg v hv.1, ht g hg v hv.2⟩

theorem StableOn.sup (hu : StableOn ρ H U) (ht : StableOn ρ H T) : StableOn ρ H (U ⊔ T) := by
  intro g hg v hv
  obtain ⟨u,hu',t,ht',rfl⟩ := Submodule.mem_sup.mp hv
  rw [map_add]
  exact Submodule.mem_sup.mpr ⟨_,hu g hg u hu',_,ht g hg t ht',rfl⟩

theorem subspacesFinite (F V : Type*) [Field F] [AddCommGroup V] [Module F V] [Finite V] :
    Finite (Submodule F V) :=
  Finite.of_injective (fun U : Submodule F V => (U : Set V)) SetLike.coe_injective

theorem StableOn.contains [Finite V] (h : StableOn ρ H U) (hu : U ≠ ⊥) :
    ∃ T, Constituent ρ H T ∧ T ≤ U := by
  let _ := subspacesFinite F V
  let S := {T : Submodule F V | StableOn ρ H T ∧ T ≠ ⊥ ∧ T ≤ U}
  obtain ⟨T,⟨ht,hne,hle⟩,hm⟩ := (Set.toFinite S).exists_minimal ⟨U,h,hu,le_rfl⟩
  refine ⟨T,⟨ht,hne,fun K hk hl => ?_⟩,hle⟩
  exact or_iff_not_imp_left.mpr fun h₀ =>
    le_antisymm hl (hm ⟨hk,h₀,hl.trans hle⟩ hl)

theorem Constituent.image (h : Constituent ρ H U) (τ : LinearRight F G W)
    (L : V →ₗ[F] W) (hi : Function.Injective L)
    (h₁ : ∀ g ∈ H, ∃ k ∈ H, ∀ v, τ.act g (L v) = L (ρ.act k v))
    (h₂ : ∀ k ∈ H, ∃ g ∈ H, ∀ v, τ.act g (L v) = L (ρ.act k v)) :
    Constituent τ H (U.map L) := by
  refine ⟨?_,fun he => h.nonzero
    (Submodule.map_injective_of_injective hi (he.trans (Submodule.map_bot L).symm)),?_⟩
  · rintro g hg _ ⟨v,hv,rfl⟩
    obtain ⟨k,hk,e⟩ := h₁ g hg
    exact ⟨_,h.stable k hk v hv,(e v).symm⟩
  intro T ht hT
  have hr : StableOn ρ H (T.comap L) := by
    intro k hk v hv
    obtain ⟨g,hg,e⟩ := h₂ k hk
    exact Submodule.mem_comap.mpr ((e v) ▸ ht g hg (L v) hv)
  have he : (U ⊓ T.comap L).map L = T := by
    rw [Submodule.map_inf L hi,Submodule.map_comap_eq,inf_left_comm,
      inf_eq_right.mpr hT,inf_eq_right.mpr]
    exact hT.trans (LinearMap.map_le_range)
  rcases h.minimal _ (h.stable.inf hr) inf_le_left with h₀|h₀
  · exact .inl (he.symm.trans (by rw [h₀,Submodule.map_bot]))
  · exact .inr (he.symm.trans (by rw [h₀]))

theorem semisimple_of_simple (h : ρ.Simple) : Semisimple ρ ⊤ := by
  intro T he
  by_cases hn : (⊤ : Submodule F V) = ⊥
  · exact top_unique (hn.symm ▸ (bot_le : (⊥ : Submodule F V) ≤ T))
  refine top_unique (he _ ⟨fun _ _ _ _ => Submodule.mem_top,hn,?_⟩)
  intro U hu _
  exact h U fun g => by
    rintro _ ⟨v,hv,rfl⟩
    exact hu g (Subgroup.mem_top g) v hv

end GI.Vector.Affine
