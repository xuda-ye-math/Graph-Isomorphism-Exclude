module

public import GITheory.Abelian.Heavy.Accept

@[expose] public section

/-!
# Uniqueness and invariance under transport

Every normal subgroup containing more than half the mass contains the
accepted subgroup. Indeed, otherwise its intersection with the accepted
subgroup is central, so the large central quotient would fit inside
the small complementary budget.
-/

namespace GI.Abelian.Heavy

open GI.Height Subgroup

variable {K L : Type} [Group K] [Finite K] [Group L] [Finite L]

theorem center_quotient_le {G : Type} [Group G] [Finite G] (f : G →* K)
    (hf : f.ker ≤ center G) : mass (G ⧸ center G) ≤ mass K := by
  have ker := mass.injective (inclusion hf) (inclusion_injective hf)
  have image := mass.mono f.range
  have := mass.quotient (center G)
  have := mass.kernel f
  omega

namespace Accept

variable {E : Subgroup K} [E.Normal] (h : Accept E)

include h

theorem contained (N : Subgroup K) [N.Normal] (hN : mass K < 2 * mass N) : E ≤ N := by
  rcases h.separation N inferInstance with le | central
  · exact le
  let f := (QuotientGroup.mk' N).comp E.subtype
  have ker : f.ker ≤ center E := by
    intro x hx
    have he : x.val ∈ N := (QuotientGroup.eq_one_iff x.val).mp hx
    exact mem_center_iff.mpr fun y => Subtype.ext
      (mem_centralizer_iff.mp (central he) y.val y.property)
  have := center_quotient_le f ker
  have := mass.quotient N
  have := split E
  have := h.strict
  omega

theorem unique {F : Subgroup K} [F.Normal] (g : Accept F) : E = F :=
  le_antisymm (h.contained _ g.large) (g.contained _ h.large)

/-- Isomorphic coordinate groups can transport the unique choice, even
when the two computations use different chief series. -/
theorem transport {F : Subgroup L} [F.Normal] (g : Accept F) (e : K ≃* L) :
    E.map e.toMonoidHom = F := by
  have map_big {A B : Type} [Group A] [Finite A] [Group B] [Finite B]
      {U : Subgroup A} [U.Normal] {V : Subgroup B} [V.Normal]
      (a : Accept U) (b : Accept V) (f : A ≃* B) : V ≤ U.map f.toMonoidHom := by
    have := (inferInstance : U.Normal).map f.toMonoidHom f.surjective
    apply b.contained
    rw [← mass.congr f, ← mass.congr (U.equivMapOfInjective f.toMonoidHom f.injective)]
    exact a.large
  refine le_antisymm (map_le_iff_le_comap.mpr ?_) (map_big h g e)
  intro x hx
  obtain ⟨y, hy, eq⟩ := map_big g h e.symm hx
  change e.symm y = x at eq
  exact (show e x ∈ F from by rwa [← eq, e.apply_symm_apply])

theorem characteristic : E.Characteristic :=
  characteristic_iff_map_eq.mpr fun e => h.transport h e

end Accept
end GI.Abelian.Heavy
