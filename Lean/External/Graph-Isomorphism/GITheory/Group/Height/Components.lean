module

public import GITheory.Group.Height.Mass
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

@[expose] public section

/-!
# Mass in products, subdirect products and abelian prime powers
-/

namespace GI.Height.mass

universe u

variable {G H : Type u} [Group G] [Group H] [Finite G] [Finite H]

theorem image (p : G →* H) (hp : Function.Surjective p) : mass H ≤ mass G :=
  (Nat.le_add_left _ _).trans (surjection p hp).ge

theorem normal (K : Subgroup G) [K.Normal] : mass K ≤ mass G :=
  (Nat.le_add_right _ _).trans (quotient K).ge

omit [Finite G] in
theorem image_normal (K : Subgroup G) [hn : K.Normal] (p : G →* H) :
    mass (p.comp K.subtype).range ≤ mass p.range := by
  let J := K.map p.rangeRestrict
  have : J.Normal := hn.map _ p.rangeRestrict_surjective
  have he : J.map p.range.subtype = (p.comp K.subtype).range := by
    rw [show J = _ from rfl,Subgroup.map_map,p.subtype_comp_rangeRestrict,
      MonoidHom.range_comp,Subgroup.subtype_range]
  rw [← he,← congr (J.equivMapOfInjective _ p.range.subtype_injective)]
  exact normal J

theorem subdirect {ι : Type*} {B : ι → Type u} [∀ i, Group (B i)] [∀ i, Finite (B i)]
    (s : Finset ι) (f : ∀ i, G →* B i) (hsep : ∀ g, (∀ i ∈ s, f i g = 1) → g = 1) :
    mass G ≤ ∑ i ∈ s, mass (f i).range := by
  classical
  induction s using Finset.induction_on generalizing G with
  | empty =>
    have : Subsingleton G := ⟨fun g h => (hsep g (by simp)).trans (hsep h (by simp)).symm⟩
    rw [zero,Finset.sum_empty]
  | @insert i s hi ih =>
    let K := (f i).ker
    have hrec : mass K ≤ ∑ j ∈ s, mass ((f j).comp K.subtype).range := by
      apply ih (fun j => (f j).comp K.subtype)
      intro g hg
      apply Subtype.ext
      apply hsep
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj'
      · exact g.property
      exact hg j hj'
    rw [Finset.sum_insert hi,kernel (f i),add_comm]
    exact Nat.add_le_add_left (hrec.trans (Finset.sum_le_sum (fun j _ => image_normal K (f j)))) _

theorem prime {p : ℕ} (hp : p.Prime) (h : Nat.card G = p) : mass G = Nat.log 2 p := by
  have : Fact p.Prime := ⟨hp⟩
  have := isSimpleGroup_of_prime_card h
  rw [simple]
  rcases basic_cases G with he|⟨n,hn,⟨e⟩,_⟩
  · rwa [h] at he
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have ht := congrArg (2 * ·) (Nat.card_congr e.toEquiv)
  rw [h,two_mul_nat_card_alternatingGroup,Nat.card_perm,Nat.card_fin] at ht
  have hd : 2*6 ∣ 2*p := by
    rw [ht]
    exact dvd_trans (show 2*6 ∣ Nat.factorial 5 by decide) (Nat.factorial_dvd_factorial hn)
  have heq := (hp.eq_one_or_self_of_dvd 6 (Nat.dvd_of_mul_dvd_mul_left (by decide) hd)).resolve_left
    (by decide)
  exact ((by decide : ¬ Nat.Prime 6) (heq.symm ▸ hp)).elim

theorem abelian_prime_power [IsMulCommutative G] {p m : ℕ} (hp : p.Prime)
    (h : Nat.card G = p^m) : mass G = m * Nat.log 2 p := by
  induction m generalizing G with
  | zero =>
    rw [pow_zero,Nat.card_eq_one_iff_unique] at h
    have := h.1
    rw [zero,zero_mul]
  | succ m ih =>
    have : Fact p.Prime := ⟨hp⟩
    rw [pow_succ] at h
    obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' (G := G) p (h.symm ▸ dvd_mul_left p _)
    let K := Subgroup.zpowers x
    have hk : Nat.card K = p := (Nat.card_zpowers _).trans hx
    have := Subgroup.normal_of_isMulCommutative K
    have := (QuotientGroup.mk'_surjective K).isMulCommutative
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup K,hk] at h
    rw [quotient K,prime hp hk,ih (Nat.eq_of_mul_eq_mul_right hp.pos h),Nat.succ_mul,add_comm]

end GI.Height.mass
