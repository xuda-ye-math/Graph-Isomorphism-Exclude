module

public import GITheory.Abelian.Heavy.Accept

@[expose] public section

/-!
# Detecting the centralizer of an accepted subgroup

A normal subgroup of the cover containing the centralizer preimage is
already that preimage if it misses any element above the accepted
subgroup. A single nonabelian simple projection supplies this witness.
-/

namespace GI.Abelian.Heavy

open Subgroup Function

variable {G K : Type} [Group G] [Group K] [Finite K] {π : G →* K}
  {E : Subgroup K} [E.Normal] {W : Subgroup G}

theorem Accept.simple_lift (accept : Accept E) (onto : Surjective π) (hw : W = E.comap π) :
    ∃ (T : Type) (_ : Group T) (_ : IsSimpleGroup T) (_ : Group.IsPerfect T) (p : W →* T),
      Surjective p ∧ (π.comp W.subtype).ker ≤ p.ker := by
  have : Nontrivial E := E.nontrivial_iff_ne_bot.mpr accept.nontrivial
  have := accept.perfect
  obtain ⟨N, _, _⟩ := exists_simple_quotient E
  let f := (π.comp W.subtype).codRestrict E fun x => hw.le x.property
  have hf : Surjective f := by
    intro y
    obtain ⟨x, hx⟩ := onto y.val
    exact ⟨⟨x, hw.ge (mem_comap.mpr (hx.symm ▸ y.property))⟩, Subtype.ext hx⟩
  let q := QuotientGroup.mk' N
  have hq : Surjective q := QuotientGroup.mk'_surjective _
  have := Group.IsPerfect.ofSurjective hq
  refine ⟨E ⧸ N, inferInstance, inferInstance, inferInstance, q.comp f, hq.comp hf, ?_⟩
  intro x hx
  have he : f x = 1 := Subtype.ext (MonoidHom.mem_ker.mp hx)
  exact MonoidHom.mem_ker.mpr (by rw [MonoidHom.comp_apply, he, map_one])

theorem Accept.centralizer_preimage (accept : Accept E) (onto : Surjective π)
    {U : Subgroup G} [U.Normal] (hle : (centralizer (E : Set K)).comap π ≤ U)
    (hmiss : ¬E.comap π ≤ U) : U = (centralizer (E : Set K)).comap π := by
  have hk := (π.ker_le_comap (centralizer (E : Set K))).trans hle
  apply le_antisymm _ hle
  apply map_le_iff_le_comap.mp
  refine (accept.separation _ ((inferInstance : U.Normal).map π onto)).resolve_left ?_
  intro he
  apply hmiss
  exact (comap_mono he).trans (comap_map_eq_self hk).le

omit [Finite K] [E.Normal] in
theorem center_preimage (π : G →* K) (E : Subgroup K) :
    ((center E).map E.subtype).comap π = E.comap π ⊓ (centralizer (E : Set K)).comap π := by
  ext g
  rw [mem_inf, mem_comap, mem_comap, mem_comap, mem_centralizer_iff]
  constructor
  · rintro ⟨x, hx, he⟩
    rw [← he]
    exact ⟨x.property, fun y hy => congrArg Subtype.val (mem_center_iff.mp hx ⟨y, hy⟩)⟩
  rintro ⟨hg, hc⟩
  exact ⟨⟨π g, hg⟩, mem_center_iff.mpr (fun y => Subtype.ext (hc y y.property)), rfl⟩

end GI.Abelian.Heavy
