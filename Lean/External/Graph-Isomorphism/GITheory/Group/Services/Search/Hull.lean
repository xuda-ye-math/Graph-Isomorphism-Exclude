module

public import GITheory.Group.Services.Search.Measure

@[expose] public section

/-!
# Growing a normal subgroup of a point stabilizer

If N is transitive and S is a point stabilizer, S surjects onto G/N.
Consequently the normal closure in G of a normal subgroup D of S has
the same image in G/N as D. This gives a direct test for a minimal
normal subgroup without recursively computing a second series.
-/

namespace GI.Service

open Subgroup

variable {G : Type*} [Group G] {S : Subgroup G}

abbrev hull (D : Subgroup S) : Subgroup G := normalClosure (D.map S.subtype : Set G)

theorem into_hull (D : Subgroup S) : D ≤ (hull D).subgroupOf S :=
  fun _ hx => subset_normalClosure (mem_map_of_mem S.subtype hx)

theorem hull_nontrivial {D : Subgroup S} (hd : D ≠ ⊥) : hull D ≠ ⊥ := by
  intro he
  apply hd
  apply bot_unique
  intro x hx
  have hm : x.val ∈ hull D := into_hull D hx
  rw [he,mem_bot] at hm
  exact mem_bot.mpr (Subtype.ext hm)

theorem hull_le (D : Subgroup S) {N : Subgroup G} [N.Normal]
    (hle : D ≤ N.subgroupOf S) : hull D ≤ N :=
  normalClosure_le_normal (map_le_iff_le_comap.mpr hle)

variable {N : Subgroup G} [N.Normal]
    (hs : Function.Surjective ((QuotientGroup.mk' N).comp S.subtype))
    (D : Subgroup S) [D.Normal]

include hs

theorem image_hull :
    (hull D).map (QuotientGroup.mk' N) = D.map ((QuotientGroup.mk' N).comp S.subtype) := by
  let q := QuotientGroup.mk' N
  have := (inferInstance : D.Normal).map _ hs
  refine le_antisymm (map_le_iff_le_comap.mpr (normalClosure_le_normal ?_)) ?_
  · exact map_le_iff_le_comap.mp (by rw [map_map])
  rw [← map_map]
  exact map_mono (show D.map S.subtype ≤ hull D from subset_normalClosure)

theorem split_hull (hn : N ≤ hull D) :
    (hull D).subgroupOf S = D ⊔ N.subgroupOf S := by
  let q := QuotientGroup.mk' N
  have he : (q.comp S.subtype).ker = N.subgroupOf S := by
    ext x
    exact QuotientGroup.eq_one_iff x.val
  rw [← he,← comap_map_eq,← image_hull hs D,← comap_comap]
  exact (congrArg (fun A => A.comap S.subtype)
    (comap_map_eq_self ((QuotientGroup.ker_mk' N).le.trans hn))).symm

theorem derived_le (hc : IsMulCommutative D) : ⁅hull D,hull D⁆ ≤ N := by
  rw [← QuotientGroup.ker_mk' N,← Subgroup.map_eq_bot_iff,map_commutator,
    image_hull hs D,← map_commutator,commutator_eq_bot_iff_le_centralizer.mpr
      (le_centralizer_iff_isMulCommutative.mpr hc),Subgroup.map_bot]

end GI.Service
