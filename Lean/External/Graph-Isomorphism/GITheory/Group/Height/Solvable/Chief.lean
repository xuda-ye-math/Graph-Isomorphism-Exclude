module

public import GITheory.Group.Height.Solvable.Commutators
public import GITheory.Group.Linear.Solvable

@[expose] public section

/-!
# Contraction on every chief factor of a solvable group

A solvable irreducible linear image has order at most |V|^13,
where V is the abelian minimal normal subgroup acted on. The kernel
contains V itself, forcing a uniform contraction of binary volume.
-/

namespace GI.Height.Derived

open Subgroup ChiefStep
open scoped IsMulCommutative Linear

universe u

variable {G : Type u} [Group G] [Finite G] [Group.IsSolvable G]

private theorem image {M : Subgroup G} [M.Normal] [ha : IsMulCommutative M]
    (p : ℕ) [Fact p.Prime] [Module (ZMod p) (Additive M)] (hm : MinimalNormal M) :
    ∃ (K : Type u) (_ : Group K) (_ : Finite K) (_ : Group.IsSolvable K)
      (f : G →* K), f.ker = centralizer (M : Set G) ∧
        27 * volume K ≤ 26 * volume G := by
  let σ := Affine.representation M p
  have hi := Affine.irreducible M p hm
  have hk := Affine.representation_kernel M p
  have hl : M ≤ (Affine.representation M p).ker := by
    rw [hk]
    exact le_centralizer_iff_isMulCommutative.mpr ha
  have : Group.IsSolvable σ.range :=
    Group.isSolvable_of_surjective σ.rangeRestrict_surjective
  refine ⟨_,inferInstance,inferInstance,inferInstance,σ.rangeRestrict,
    (MonoidHom.ker_rangeRestrict _).trans hk,?_⟩
  have hu := Linear.solvable_irreducible _ σ.range hi.range
  rw [abelianOrder.of_solvable,Nat.card_congr Additive.toMul] at hu
  have hh : Nat.card σ.range ≤ 2^(26 * volume M) := by
    have h := (Nat.le_mul_of_pos_left _ (by decide : 0 < 4)).trans hu
    have h' := h.trans (Nat.pow_le_pow_left (volume.bounds M).2 _)
    rwa [← pow_mul,show 2*volume M*13 = 26*volume M by omega] at h'
  have hh' := (volume.le_log σ.range).trans ((Nat.log_mono_right hh).trans
    (Nat.log_pow (by decide : 1 < 2) _).le)
  have hv := volume.kernel σ
  have hw : volume M ≤ volume σ.ker := volume.injective _ (inclusion_injective hl)
  omega

theorem minimal {M : Subgroup G} [M.Normal] (hm : MinimalNormal M) :
    ∃ (K : Type u) (_ : Group K) (_ : Finite K) (_ : Group.IsSolvable K)
      (f : G →* K), f.ker = centralizer (M : Set G) ∧
        27 * volume K ≤ 26 * volume G := by
  have ha := hm.abelian_of_solvable
  obtain ⟨p,hp,he⟩ := hm.prime_exponent
  have hpp : Fact p.Prime := ⟨hp⟩
  let hmod : Module (ZMod p) (Additive M) := AddCommGroup.zmodModule (by
    intro x
    apply Additive.toMul.injective
    rw [toMul_nsmul,he]; rfl)
  exact image p hm

theorem contracted {m : ℕ}
    (hi : ∀ (K : Type u) [Group K] [Finite K] [Group.IsSolvable K],
      27 * volume K ≤ 26 * volume G → Subgroup.derivedSeries K m = ⊥) : Drops G m := by
  intro E _
  by_cases he : E = ⊥
  · have hb : ⁅Subgroup.derivedSeries G m,E⁆ = ⊥ :=
      bot_unique ((commutator_le_right _ E).trans he.le)
    rw [volume.congr (MulEquiv.subgroupCongr hb),volume.zero _]
    exact Nat.zero_le _
  obtain ⟨A,_,ha⟩ := exists_chief_below he
  have := section_normal (B := A) (U := E)
  let f := QuotientGroup.mk' A
  have := Group.isSolvable_of_surjective (QuotientGroup.mk'_surjective A)
  obtain ⟨K,_,_,_,q,hk,hv⟩ := minimal ha.section_minimal
  have hq := volume.quotient A
  have hh := Subgroup.map_derivedSeries_le_derivedSeries q m
  rw [hi K (by omega),le_bot_iff,Subgroup.map_eq_bot_iff,hk] at hh
  have hd : ⁅Subgroup.derivedSeries G m,E⁆ ≤ A := by
    have hb : ⁅Subgroup.derivedSeries G m,E⁆.map f = ⊥ := by
      rw [map_commutator,commutator_eq_bot_iff_le_centralizer]
      exact (Subgroup.map_derivedSeries_le_derivedSeries f _).trans hh
    exact ((Subgroup.map_eq_bot_iff _).mp hb).trans (QuotientGroup.ker_mk' A).le
  have hx := volume.interval ha.strict.le
  have : Nontrivial (sectionGroup A E) :=
    (Subgroup.nontrivial_iff_ne_bot _).mpr ha.section_minimal.nontrivial
  have := volume.pos (sectionGroup A E)
  exact (volume.injective _ (inclusion_injective hd)).trans (by omega)

end GI.Height.Derived



