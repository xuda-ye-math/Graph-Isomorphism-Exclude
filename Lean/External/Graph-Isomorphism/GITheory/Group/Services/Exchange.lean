module

public import GITheory.Group.Services.Mass

@[expose] public section

/-!
# Passing a nonabelian simple quotient through an abelian layer

For a normal subgroup P and a nonabelian simple quotient H/N, the
image of P is trivial or perfect. Hence every abelian image of P
is already obtained from P intersect N. This complements the reverse
calculation for abelian quotients and nonabelian chief factors.
-/

namespace GI

variable {G H : Type*} [Group G] [Group H]

namespace ChiefStep

theorem commutator_le_ker (q : H →* G) {P : Subgroup H} {D : Subgroup G}
    (hle : P.map q ≤ D) (ha : IsMulCommutative D) : ⁅P, P⁆ ≤ q.ker := by
  apply (Subgroup.map_eq_bot_iff _).mp
  rw [Subgroup.map_commutator]
  have hd : ⁅D, D⁆ = ⊥ := Subgroup.commutator_eq_bot_iff_le_centralizer.mpr
    (Subgroup.le_centralizer_iff_isMulCommutative.mpr ha)
  exact bot_unique ((Subgroup.commutator_mono hle hle).trans hd.le)

theorem image_eq_inf_of_simple (N : Subgroup H) [N.Normal] [IsSimpleGroup (H ⧸ N)]
    (hna : ¬ IsMulCommutative (H ⧸ N)) (P : Subgroup H) [hp : P.Normal]
    (q : H →* G) (hcomm : ⁅P, P⁆ ≤ q.ker) : P.map q = (P ⊓ N).map q := by
  let p := QuotientGroup.mk' N
  have := Simple.perfect_of_nonabelian hna
  have hs : Group.IsPerfect (P.map p) := by
    rcases (hp.map p (QuotientGroup.mk'_surjective N)).eq_bot_or_eq_top with he | he
    · rw [he]; infer_instance
    · rw [he]; infer_instance
  have he : (⁅P, P⁆).map p = P.map p := by
    rw [Subgroup.map_commutator, Subgroup.commutator_eq_self]
  have hle : P ≤ ⁅P, P⁆ ⊔ N := by
    have ht := Subgroup.le_comap_map p P
    rwa [← he, Subgroup.comap_map_eq, show p.ker = N from QuotientGroup.ker_mk' N] at ht
  refine le_antisymm ?_ (Subgroup.map_mono inf_le_left)
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.mp hy
  obtain ⟨a, ha, b, hb, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp (hle hx)
  have hb' := (P.mul_mem_cancel_left (Subgroup.commutator_le_self P ha)).mp hx
  exact ⟨b, ⟨hb', hb⟩, by rw [map_mul, MonoidHom.mem_ker.mp (hcomm ha), one_mul]⟩

theorem image_eq_of_simple {B U : Subgroup G} [B.Normal] [U.Normal]
    (ha : IsMulCommutative (sectionGroup B U)) (f : H →* G)
    (N : Subgroup H) [N.Normal] [IsSimpleGroup (H ⧸ N)] (hna : ¬ IsMulCommutative (H ⧸ N)) :
    sectionGroup B (f.range ⊓ U) = sectionGroup B (N.map f ⊓ U) := by
  let q := QuotientGroup.mk' B
  let P := U.comap f
  have hle : P.map (q.comp f) ≤ sectionGroup B U := by
    rw [← Subgroup.map_map]
    exact Subgroup.map_mono ((Subgroup.map_comap_eq f U).le.trans inf_le_right)
  have he : (P ⊓ N).map f = N.map f ⊓ U := by
    refine le_antisymm (le_inf (Subgroup.map_mono inf_le_right)
      (Subgroup.map_le_iff_le_comap.mpr inf_le_left)) ?_
    rintro y ⟨⟨x, hx, rfl⟩, hy⟩
    exact ⟨x, ⟨hy, hx⟩, rfl⟩
  have h := image_eq_inf_of_simple N hna P _ (commutator_le_ker _ hle ha)
  rw [← Subgroup.map_map, ← Subgroup.map_map, he, show P.map f = _ from Subgroup.map_comap_eq f U] at h
  exact h

end ChiefStep

namespace ChiefSeries

open ChiefStep

theorem part_eq_of_simple {U : Subgroup G} (c : ChiefSeries G U) (f : H →* G)
    (N : Subgroup H) [N.Normal] [IsSimpleGroup (H ⧸ N)] (hna : ¬ IsMulCommutative (H ⧸ N)) :
    c.part true f.range = c.part true (N.map f) := by
  induction c with
  | bot => rfl
  | @step B U _ _ rest h ih =>
    rw [part, part, ih]
    by_cases ha : IsMulCommutative (sectionGroup B U)
    · rw [image_eq_of_simple ha f N hna]
    · simp [ha]

end ChiefSeries

end GI
