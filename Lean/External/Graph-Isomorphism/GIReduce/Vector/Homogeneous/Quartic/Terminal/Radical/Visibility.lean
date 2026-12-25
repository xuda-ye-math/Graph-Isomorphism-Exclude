module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Radical.Criterion

@[expose] public section

/-!
# A chief factor that survives the hidden kernel

If the base image is solvable and the upper image is not, a chief
section embeds in a quotient of the visible group. Its relative
centralizer consequently contains the full hidden kernel, and the
simple-factor bound applies to that section alone.
-/

namespace GI.Vector.Homogeneous.Terminal.Radical

open GI.ChiefStep GI.Service GI.Position.Batches Subgroup

variable {G L X : Type} [Group G] [Group L] [Fintype X]
    (D : Domain G X) (π : G →* L) {B U : Subgroup G} [B.Normal]
    (hb : Group.IsSolvable (B.map π)) (hu : ¬ Group.IsSolvable (U.map π))

include D hb hu in
theorem nonsolvable : ¬ Group.IsSolvable (sectionGroup B U) := by
  intro h
  let _ := Finite.of_injective _ D.faithful
  have hc := card_le_degree_pow D.ρ D.faithful
  rw [Nat.card_eq_fintype_card (α := X)] at hc
  let T := terminal U (Fintype.card X * Fintype.card X)
  have ht : T ≤ B := ((criterion D (QuotientGroup.mk' B) U).mpr h).trans
    (QuotientGroup.ker_mk' B).le
  have : Group.IsPerfect T := terminal_perfect U _ (U.card_le_card_group.trans hc)
  have : Group.IsPerfect (T.map π) := Group.IsPerfect.ofSurjective (π.subgroupMap_surjective T)
  have hs : Group.IsSolvable (T.map π) :=
    Group.isSolvable_of_isSolvable_injective (inclusion_injective (map_mono ht))
  apply hu
  apply (criterion D π U).mp
  apply (Subgroup.map_eq_bot_iff _).mp
  by_contra he
  have : Nontrivial (T.map π) := (T.map π).nontrivial_iff_ne_bot.mpr he
  exact Group.IsPerfect.not_isSolvable _ hs

variable [U.Normal] (step : ChiefStep B U)

include hb hu step in
theorem disjoint :
    sectionGroup B U ⊓ π.ker.map (QuotientGroup.mk' B) = ⊥ := by
  let q := QuotientGroup.mk' B
  let _ := section_normal (B := B) (U := U)
  let _ := (inferInstance : π.ker.Normal).map q (QuotientGroup.mk'_surjective B)
  apply (step.section_minimal.inf_eq_bot_or_le (N := π.ker.map q)).resolve_right
  intro h
  have hk := map_le_iff_le_comap.mp h
  rw [comap_map_eq,QuotientGroup.ker_mk',sup_comm] at hk
  have hm : U.map π ≤ B.map π := map_le_iff_le_comap.mpr (by
    rw [comap_map_eq]
    exact hk)
  exact hu (Group.isSolvable_of_isSolvable_injective (inclusion_injective hm))

include hb hu step in
theorem hidden_le : π.ker ≤ GI.ChiefStep.centralizer B U := by
  let q := QuotientGroup.mk' B
  let _ := section_normal (B := B) (U := U)
  let _ := (inferInstance : π.ker.Normal).map q (QuotientGroup.mk'_surjective B)
  apply map_le_iff_le_comap.mp
  apply commutator_eq_bot_iff_le_centralizer.mp
  rw [commutator_comm]
  exact bot_unique ((commutator_le_inf _ _).trans (disjoint π hb hu step).le)

include hb hu step in
theorem visible {d : ℕ} (hg : GammaHat d π.range) : GammaHat d (sectionGroup B U) := by
  let q := QuotientGroup.mk' B
  let J := π.ker.map q
  let _ : J.Normal := (inferInstance : π.ker.Normal).map q (QuotientGroup.mk'_surjective B)
  let f := QuotientGroup.mk' J
  have hp : Function.Surjective (f.comp q) :=
    (QuotientGroup.mk'_surjective J).comp (QuotientGroup.mk'_surjective B)
  have hk : π.ker ≤ (f.comp q).ker := by
    intro g h
    exact (QuotientGroup.eq_one_iff (q g)).mpr (mem_map_of_mem q h)
  obtain ⟨u,h₁,_⟩ := GI.Simple.descend_range π (f.comp q) hp hk
  apply GammaHat.of_injective (f.comp (sectionGroup B U).subtype) _
    (GammaHat.of_surjective u h₁ hg)
  apply (f.comp (sectionGroup B U).subtype).ker_eq_bot_iff.mp
  apply bot_unique
  intro x hx
  have hj : x.val ∈ J := (QuotientGroup.eq_one_iff _).mp hx
  have hz : x.val ∈ (⊥ : Subgroup (G ⧸ B)) :=
    (disjoint π hb hu step).le ⟨x.property,hj⟩
  exact Subtype.ext (mem_bot.mp hz)

include hb hu step in
theorem retained [Finite L] (hπ : Function.Surjective π)
    (M : Subgroup G) (hM : M.Normal) (hm : Group.IsSolvable (M.map π)) :
    M ≤ GI.ChiefStep.centralizer B U := by
  let q := QuotientGroup.mk' B
  let _ := section_normal (B := B) (U := U)
  let _ := hM.map q (QuotientGroup.mk'_surjective B)
  have h : ¬ sectionGroup B U ≤ M.map q := by
    intro hl
    have hk := map_le_iff_le_comap.mp hl
    rw [comap_map_eq,QuotientGroup.ker_mk'] at hk
    obtain ⟨c⟩ := GI.ChiefSeries.exists_for (⊤ : Subgroup L)
    have := hM.map π hπ
    have := (inferInstance : B.Normal).map π hπ
    have he : U.map π ≤ c.intersection := by
      apply (Subgroup.map_mono hk).trans
      rw [Subgroup.map_sup]
      exact sup_le (c.le_intersection _) (c.le_intersection _)
    exact hu (Group.isSolvable_of_isSolvable_injective (inclusion_injective he))
  apply map_le_iff_le_comap.mp
  apply commutator_eq_bot_iff_le_centralizer.mp
  rw [commutator_comm]
  exact bot_unique ((commutator_le_inf _ _).trans
    ((step.section_minimal.inf_eq_bot_or_le (N := M.map q)).resolve_right h).le)

end GI.Vector.Homogeneous.Terminal.Radical
