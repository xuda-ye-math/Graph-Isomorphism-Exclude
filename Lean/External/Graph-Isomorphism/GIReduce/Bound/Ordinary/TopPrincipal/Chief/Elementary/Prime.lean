module

public import GIReduce.Bound.Ordinary.TopPrincipal.Chief.Elementary.Basic

@[expose] public section

/-!
# Recovering the characteristic of an abelian atom

A simple subgroup meeting an abelian normal section nontrivially
is contained in that section. Its nonidentity elements have prime
order. The permutation degree bounds this prime, so it suffices to
test powers of the lift against the lower subgroup by sifting.
-/

namespace GI.Vector.Affine.Frame.Chief

open GI.ChiefStep GI.Service Subgroup

theorem prime_of_atom {G : Type*} [Group G] {A : Subgroup G} [A.Normal]
    [IsMulCommutative A] {g : G} (hg : SimpleAt g) (ha : g ∈ A) : (orderOf g).Prime := by
  obtain ⟨hn,S,_,hs,hm⟩ := hg
  have hle : S ≤ A := by
    apply subgroupOf_eq_top.mp
    apply (inferInstance : (A.subgroupOf S).Normal).eq_bot_or_eq_top.resolve_left
    intro he
    have h : (⟨g,hm⟩ : S) ∈ A.subgroupOf S := ha
    rw [he,mem_bot] at h
    exact hn (congrArg Subtype.val h)
  have : IsMulCommutative S := isMulCommutative_anti hle
  have hp : (Nat.card S).Prime := Group.is_simple_iff_prime_card.mp hs
  have hd := orderOf_dvd_natCard (⟨g,hm⟩ : S)
  rw [Subgroup.orderOf_mk] at hd
  have he := (hp.eq_one_or_self_of_dvd _ hd).resolve_left (mt orderOf_eq_one_iff.mp hn)
  exact he.symm ▸ hp

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    (N : Frame.{0,0} p P d) (B : N.NormalNode)

theorem prime_small (g : N.G) (hp : (orderOf (QuotientGroup.mk' B.group g)).Prime) :
    orderOf (QuotientGroup.mk' B.group g) ≤ Fintype.card P := by
  have hd := (orderOf_map_dvd (QuotientGroup.mk' B.group) g).trans
    ((orderOf_dvd_natCard g).trans (card_dvd_of_injective N.π.toPerm N.faithful))
  rw [Nat.card_perm,Nat.card_eq_fintype_card] at hd
  exact hp.dvd_factorial.mp hd

variable [DecidableEq P]

theorem member_power (g : N.G) (q : ℕ) :
    N.domain.member B.gens (binaryPow g q) ↔ QuotientGroup.mk' B.group g ^ q = 1 := by
  rw [N.domain.member_iff,B.generated,binaryPow_eq,← map_pow]
  exact (QuotientGroup.eq_one_iff _).symm

def atomPrime (g : N.G) (hp : (orderOf (QuotientGroup.mk' B.group g)).Prime) :
    {q : ℕ // q.Prime ∧ q ≤ Fintype.card P ∧ QuotientGroup.mk' B.group g ^ q = 1} := by
  have h : ∃ q ∈ List.range (Fintype.card P + 1),
      Nat.Prime q ∧ N.domain.member B.gens (binaryPow g q) := by
    exact ⟨_,List.mem_range.mpr (Nat.lt_succ_of_le (prime_small N B g hp)),hp,
      (member_power N B g _).mpr (pow_orderOf_eq_one _)⟩
  let q := pick _ _ h
  exact ⟨q.val,q.property.2.1,Nat.le_of_lt_succ (List.mem_range.mp q.property.1),
    (member_power N B g _).mp q.property.2.2⟩

end GI.Vector.Affine.Frame.Chief
