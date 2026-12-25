module

public import GITheory.Vector.Affine.Principal.Enriched

@[expose] public section

/-!
# Vanishing of the radical on an active algebra

A radical element kills each simple constituent of the enlarged action.
Otherwise the vector it produces is cyclic in that constituent and a
left multiple of the radical element would fix a nonzero vector.
-/

namespace GI.FiniteAlgebra.LinearRight

open Module

variable {F G V : Type*} [Field F] [Group G] [AddCommGroup V] [Module F V]
  (ρ : LinearRight F G V)

open GI.Vector.Affine Solvable

variable [Finite V] (he : IsField (ρ.intertwiners ⊤)) {U J : Subgroup G}

include he in
theorem layer_semisimple (h : Semisimple ρ.enriched (ρ.enrichedGroup J)) :
    IsSemisimpleRing (ρ.layerAlgebra J) := by
  let A := ρ.layerAlgebra J
  have : IsArtinianRing A := IsArtinianRing.of_finite F A
  apply IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr
  apply bot_unique
  intro x hx
  apply Subtype.ext
  apply LinearMap.ker_eq_top.mp
  apply h
  intro W hw v hv
  change x.val v = 0
  by_contra hz
  have hm : x.val v ∈ W := ρ.enriched_stable he hw.stable x.property v hv
  let C := (Solvable.evaluate A (x.val v)).range
  have hc : C ≤ W := by
    rintro _ ⟨a,rfl⟩
    exact ρ.enriched_stable he hw.stable a.property _ hm
  have ht : StableOn ρ.enriched (ρ.enrichedGroup J) C := by
    rintro g hg _ ⟨a,rfl⟩
    exact ⟨⟨_,ρ.enriched_contains hg⟩*a,rfl⟩
  have hn : C ≠ ⊥ := fun e => hz (e.le (show x.val v ∈ C from ⟨1,rfl⟩))
  obtain ⟨y,hy⟩ := ((hw.minimal _ ht hc).resolve_left hn).ge hv
  have hh := Radical.nilpotent_of_mem_jacobson ((Ring.jacobson A).mul_mem_left y hx)
  have heq : (1 - y*x : A).val v = 0 := sub_eq_zero.mpr hy.symm
  have hv0 : v = 0 := unit_injective hh.isUnit_one_sub (heq.trans (map_zero _).symm)
  exact hz (hv0.symm ▸ map_zero x.val)

include he in
theorem normal_semisimple (hs : ρ.Simple) (U : Subgroup G) [U.Normal] :
    IsSemisimpleRing (ρ.layerAlgebra U) :=
  ρ.layer_semisimple he (semisimple_normal (ρ.enriched_simple hs) (ρ.enrichedGroup U))

include he in
theorem factor_semisimple (hs : ρ.Simple) (U : Subgroup G) [U.Normal]
    (J : Subgroup G) (hle : J ≤ U) (hn : U ≤ Subgroup.normalizer (J : Set G)) :
    IsSemisimpleRing (ρ.layerAlgebra J) := by
  apply ρ.layer_semisimple he
  apply (semisimple_normal (ρ.enriched_simple hs) (ρ.enrichedGroup U)).restrict
  · exact fun g hg => ⟨hle hg.1,hg.2⟩
  intro g hg
  apply Subgroup.mem_normalizer_iff.mpr
  intro a
  rw [Subgroup.mem_prod,Subgroup.mem_prod,and_iff_left (Subgroup.mem_top _),
    and_iff_left (Subgroup.mem_top _)]
  exact Subgroup.mem_normalizer_iff.mp (hn hg.1) _

end GI.FiniteAlgebra.LinearRight
