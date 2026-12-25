module

public import GIReduce.Bound.Ordinary.TopPrincipal.Isotropic.ScalarCharacter
public import GIReduce.Bound.Ordinary.TopPrincipal.Isotropic.Section

@[expose] public section

/-!
# Vanishing of the scalar character on a chief factor

A nontrivial invariant character on a minimal normal subgroup would
be injective. Finite-field units are cyclic, whereas a chief factor
supporting a full projective matrix basis cannot be cyclic.
-/

noncomputable section

namespace GI.Vector.Coordinates.Isotropic

open Module GI.FiniteAlgebra GI.Vector.Affine.Frame
open scoped TensorProduct

open GI.ChiefStep

theorem trivial_character {T D : Type} [Group T] [Group D] [IsCyclic D]
    {M : Subgroup T} [M.Normal] (hm : MinimalNormal M) (hn : ¬ IsCyclic M)
    (χ : M →* D) (hc : ∀ g : T, ∀ x : M, χ (MulAut.conjNormal g x) = χ x) :
    ∀ x, χ x = 1 := by
  intro y
  by_contra hy
  have : Nontrivial χ.range :=
    ⟨χ.rangeRestrict y,1,fun h => hy (congrArg Subtype.val h)⟩
  apply hn
  apply isCyclic_of_injective χ
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply bot_unique
  intro x hx
  apply Subgroup.mem_bot.mpr
  apply hm.separates χ.rangeRestrict χ.rangeRestrict_surjective
  intro g
  exact Subtype.ext ((hc g x).trans (MonoidHom.mem_ker.mp hx))

namespace Chief

variable {K X M : Type} [Field K] [AddCommGroup X] [Module K X] [Group M]
    [Nontrivial M] [FiniteDimensional K X]
    {τ : ProjectiveRight K M X} {r : ℕ} [Fact r.Prime] (H : Chief τ r)

include H in
theorem not_cyclic : ¬ IsCyclic M := by
  intro hc
  have : Nontrivial X := H.nontrivial
  let _ := FiniteDimensional.fintypeBasisIndex H.basis
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := M)
  have hs := orderOf_dvd_of_pow_eq_one (H.exponent g)
  rw [hg,Nat.card_eq_fintype_card,← finrank_eq_card_basis H.basis,finrank_linearMap] at hs
  have hr := Fact.out (p := r.Prime)
  have hdim := Nat.le_of_dvd finrank_pos H.dimension_dvd
  have e := Nat.mul_le_mul hdim hdim
  exact (Nat.not_lt_of_ge (e.trans (Nat.le_of_dvd hr.pos hs)))
    (by simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hr.one_lt hr.pos)

end Chief

variable {K G U X : Type} [Field K] [Finite K] [Group G]
    [AddCommGroup U] [Module K U] [AddCommGroup X] [Module K X] [FiniteDimensional K X]
    {L H : Subgroup G} [L.Normal] [H.Normal]
    {ρ : LinearRight K G U} {f : End K X →ₐ[K] End K U}
    {r : ℕ} [Fact r.Prime]

theorem character_vanishes (A : ChiefSection.Action ρ L H f)
    (h : ChiefStep L H) (B : Chief A.τ r)
    (a : sectionGroup L H → Kˣ)
    (ha : ∀ x, lift A.τ x ^ (Nat.card K - 1) = (a x : K) • (1 : End K X))
    (w : Profile) (hw : r ∣ w.dot w) :
    ∀ x, a x ^ w.weight = 1 := by
  let _ := section_normal (B := L) (U := H)
  have : Nontrivial (sectionGroup L H) :=
    (sectionGroup L H).nontrivial_iff_ne_bot.mpr h.section_minimal.nontrivial
  have : Nontrivial X := B.nontrivial
  obtain ⟨χ,hχ⟩ := B.scalar_character w hw a ha
  have hc : ∀ g : G ⧸ L, ∀ x : sectionGroup L H, χ (MulAut.conjNormal g x) = χ x := by
    intro g x
    obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective L g
    obtain ⟨c,he⟩ := A.normalized u⁻¹ x
    rw [inv_inv] at he
    have ht := normalized_scalar _ _ (A.σ.act u⁻¹) c _ _ he (ha x)
      (ha (ChiefSection.conjugation L H u x))
    rw [hχ,hχ]
    exact congrArg (fun b : Kˣ => b ^ w.weight) ht.symm
  intro x
  exact (hχ x).symm.trans (trivial_character h.section_minimal B.not_cyclic χ hc x)

theorem profile_split (A : ChiefSection.Action ρ L H f)
    (h : ChiefStep L H) (B : Chief A.τ r)
    (w : Profile) (hw : r ∣ w.dot w) (x : sectionGroup L H) :
    w.op (lift A.τ x) ^ (Nat.card K - 1) = 1 := by
  let _ := section_normal (B := L) (U := H)
  have : Nontrivial (sectionGroup L H) :=
    (sectionGroup L H).nontrivial_iff_ne_bot.mpr h.section_minimal.nontrivial
  choose a ha using B.scalar_order
  rw [w.op_scalar_power (ha x),← Units.val_pow_eq_pow_val,
    character_vanishes A h B a ha w hw x, Units.val_one, one_smul]

end GI.Vector.Coordinates.Isotropic

