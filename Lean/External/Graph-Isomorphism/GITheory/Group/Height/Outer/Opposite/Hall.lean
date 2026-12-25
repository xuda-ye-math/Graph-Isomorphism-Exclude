module

public import GITheory.Group.Height.Outer.Opposite.Basic

@[expose] public section

/-!
# Conjugacy of equal-order abelian Hall subgroups

Choose a conjugate maximizing the intersection by inclusion. If the
intersection is proper, select a prime dividing its relative index.
Both abelian subgroups contain full Sylow subgroups for this prime.
Conjugating inside the centralizer of the intersection aligns these
Sylows without losing any point of the intersection.
-/

namespace GI.Height.OuterBudget.Opposite

open Subgroup
open scoped Pointwise

variable {G : Type*} [Group G] [Finite G] {p : ℕ} {A B : Subgroup G}

theorem contains_sylow [Fact p.Prime] (h : ¬ p ∣ A.index) :
    ∃ P : Sylow p G, P.toSubgroup ≤ A := by
  obtain ⟨Q⟩ := (inferInstance : Nonempty (Sylow p A))
  have hQ : ¬ p ∣ (Q.toSubgroup.map A.subtype).index := by
    rw [index_map_subtype]
    exact Nat.Prime.not_dvd_mul Fact.out Q.not_dvd_index h
  exact ⟨(Q.isPGroup.map A.subtype).toSylow hQ,Subgroup.map_subtype_le _⟩

private theorem align [IsMulCommutative A] [IsMulCommutative B] [Fact p.Prime]
    (ha : ¬ p ∣ A.index) (hb : ¬ p ∣ B.index) :
    ∃ g : G, A ⊓ B ≤ A ⊓ turn B g ∧
      ∃ P : Sylow p G, P.toSubgroup ≤ A ⊓ turn B g := by
  let C := centralizer ((A ⊓ B : Subgroup G) : Set G)
  obtain ⟨P,hP⟩ := contains_sylow ha
  obtain ⟨Q,hQ⟩ := contains_sylow hb
  have hp : P.toSubgroup ≤ C := fun _ hx y hy => A.le_centralizer (hP hx) y hy.1
  have hq : Q.toSubgroup ≤ C := fun _ hx y hy => B.le_centralizer (hQ hx) y hy.2
  obtain ⟨g,hg⟩ := MulAction.exists_smul_eq C (Q.subtype hq) (P.subtype hp)
  rw [Sylow.smul_subtype] at hg
  have e : turn Q.toSubgroup g.val = P.toSubgroup := congrArg Sylow.toSubgroup
    (Sylow.subtype_injective hg)
  refine ⟨g.val,le_inf inf_le_left ?_,P,le_inf hP ?_⟩
  · intro x hx
    refine ⟨x,hx.2,?_⟩
    change g.val * x * g.val⁻¹ = x
    rw [← g.property x hx,mul_inv_cancel_right]
  · rw [← e]
    exact Subgroup.map_mono hQ

theorem hall_conjugate [IsMulCommutative A] [IsMulCommutative B]
    (hall : Nat.Coprime (Nat.card A) A.index) (size : Nat.card B = Nat.card A) :
    ∃ g : G, turn B g = A := by
  have : Finite (Subgroup G) :=
    Finite.of_injective (fun K : Subgroup G => (K : Set G)) SetLike.coe_injective
  let s := {K : Subgroup G | ∃ g : G, K = A ⊓ turn B g}
  obtain ⟨_,⟨g,rfl⟩,maximal⟩ := (Set.toFinite s).exists_maximal ⟨_,1,rfl⟩
  let D := turn B g
  have : IsMulCommutative D := Subgroup.map_isMulCommutative _ _
  have hD : Nat.card D = Nat.card A :=
    (Nat.card_congr ((MulAut.conj g).subgroupMap B).toEquiv).symm.trans size
  have hi : D.index = A.index := by rw [index_eq_card_div,index_eq_card_div,hD]
  refine ⟨g,(Subgroup.eq_of_le_of_card_ge (H := A) (K := D) ?_ hD.le).symm⟩
  by_contra h
  have hn : (A ⊓ D).relIndex A ≠ 1 :=
    fun he => h ((relIndex_eq_one.mp he).trans inf_le_right)
  obtain ⟨p,hp,hdiv⟩ := Nat.exists_prime_and_dvd hn
  let _ : Fact p.Prime := ⟨hp⟩
  have ha : ¬ p ∣ A.index :=
    hp.coprime_iff_not_dvd.mp (hall.coprime_dvd_left (hdiv.trans (relIndex_dvd_card _ _)))
  obtain ⟨t,hle,P,hP⟩ := align ha (show ¬ p ∣ D.index by rwa [hi])
  have he : A ⊓ turn D t ≤ A ⊓ D :=
    maximal ⟨t*g,by rw [turn_mul]⟩ hle
  exact P.not_dvd_index (hdiv.trans ((relIndex_dvd_index_of_le inf_le_left).trans
    (index_dvd_of_le (hP.trans he))))

end GI.Height.OuterBudget.Opposite
