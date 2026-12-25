module

public import GIReduce.Bound.Solvable.Space

@[expose] public section

/-!
# The characteristic of an elementary layer

The characteristic divides the section order and hence the factorial
of the cover degree. Only numbers up to the degree are tested for
primality and divisibility. The section order itself can have many
bits and is computed as a ratio of two subgroup orders.
-/

namespace GI.Faithful.Layer.Slice

variable {d : ℕ} {J : TopBase d} (B U : Slice J)

theorem elementary_of_solvable (hs : Group.IsSolvable B.cover.denote)
    (h : B.group < U.group) (hc : B.Classified U) : Elementary (B.factor U) := by
  rcases hc with ⟨he,_⟩|⟨hp,_⟩
  · exact he
  have := B.nontrivial U h
  exact False.elim (Group.IsPerfect.not_isSolvable (B.factor U) inferInstance)

theorem solvable_above (hs : Group.IsSolvable B.cover.denote) (h : B.group ≤ U.group) :
    Group.IsSolvable U.cover.denote := by
  apply Group.isSolvable_of_surjective (f := B.passage U h)
  intro x
  obtain ⟨g,rfl⟩ := U.cover.project_surjective x
  exact ⟨B.cover.project g,rfl⟩

def characteristic : ℕ :=
  ((List.range (J.degree + 1)).find? fun p =>
    Decidable.decide (p.Prime ∧ p ∣ B.width U)).getD 0

theorem bounded_prime {p : ℕ} (hp : p.Prime) (h : p ∣ Nat.card (B.factor U)) :
    p ≤ J.degree := by
  apply hp.dvd_factorial.mp
  have he := h.trans ((B.factor U).card_subgroup_dvd_card.trans
    (B.group.card_quotient_dvd_card.trans J.cover.group.card_subgroup_dvd_card))
  rwa [Nat.card_perm,Nat.card_fin] at he

theorem characteristic_eq (h : B.group < U.group)
    {p : ℕ} (hp : p.Prime) (he : ∀ x : B.factor U, x ^ p = 1) :
    B.characteristic U = p ∧ p ≤ J.degree := by
  have : Fact p.Prime := ⟨hp⟩
  have ha : IsPGroup p (B.factor U) := fun x => ⟨1,by rw [pow_one]; exact he x⟩
  obtain ⟨n,hn⟩ := IsPGroup.iff_card.mp ha
  have := B.nontrivial U h
  obtain ⟨x,hx⟩ := exists_ne (1 : B.factor U)
  have ho := (hp.eq_one_or_self_of_dvd (orderOf x) (orderOf_dvd_of_pow_eq_one (he x))).resolve_left
    (mt orderOf_eq_one_iff.mp hx)
  have hd : p ∣ Nat.card (B.factor U) := ho ▸ orderOf_dvd_natCard x
  have hl := B.bounded_prime U hp hd
  refine ⟨?_,hl⟩
  rw [characteristic,B.width_eq U h.le]
  cases e : (List.range (J.degree+1)).find?
      (fun k => Decidable.decide (k.Prime ∧ k ∣ Nat.card (B.factor U))) with
  | none =>
    exact False.elim (List.find?_eq_none.mp e p (List.mem_range.mpr (Nat.lt_succ_of_le hl))
      (decide_eq_true ⟨hp,hd⟩))
  | some k =>
    have hm := List.find?_some e
    obtain ⟨hk,hkd⟩ := of_decide_eq_true hm
    rw [hn] at hkd
    exact (Nat.prime_dvd_prime_iff_eq hk hp).mp (hk.dvd_of_dvd_pow hkd)

class VectorLayer : Prop where
  strict : B.group < U.group
  abelian : IsMulCommutative (B.factor U)
  prime : (B.characteristic U).Prime
  small : B.characteristic U ≤ J.degree
  powers : ∀ x : B.factor U, x ^ B.characteristic U = 1

theorem vectorLayer (h : B.group < U.group) (he : Elementary (B.factor U)) :
    B.VectorLayer U := by
  obtain ⟨hc,p,hp,hpow⟩ := he
  obtain ⟨he,hl⟩ := B.characteristic_eq U h hp hpow
  exact ⟨h,hc,he.symm ▸ hp,he.symm ▸ hl,he.symm ▸ hpow⟩

open scoped IsMulCommutative

variable [v : B.VectorLayer U]

scoped instance vectorPrime : Fact (B.characteristic U).Prime := ⟨v.prime⟩

scoped instance vectorComm : IsMulCommutative (B.factor U) := v.abelian

scoped instance vectorModule : Module (ZMod (B.characteristic U)) (Additive (B.factor U)) :=
  AddCommGroup.zmodModule (by
    intro x
    apply Additive.toMul.injective
    rw [toMul_nsmul,v.powers]; rfl)

def chart := B.coordinates U (B.characteristic U)

theorem chart_size : (B.chart U).gens.length ≤ J.degree^2 ∧
    (B.chart U).tests.length ≤ J.degree^2 := by
  obtain ⟨hg,ht⟩ := B.coordinates_length U (B.characteristic U)
  exact ⟨hg.le.trans U.length,ht.le.trans U.length⟩

end GI.Faithful.Layer.Slice
