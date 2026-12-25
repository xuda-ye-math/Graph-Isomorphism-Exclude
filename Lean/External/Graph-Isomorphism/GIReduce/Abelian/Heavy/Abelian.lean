module

public import GITheory.Group.Height.Components
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Prime.Factorial

@[expose] public section

/-!
# Mass of abelian sections of a permutation cover

Only prime divisors at most the degree need be considered. For each
such prime, the valuation is obtained by division of the section order.
No factorization of a large integer is used by the algorithm.
-/

namespace GI.Abelian.Heavy.Compute

open GI.Height

def abelian (n size : ℕ) : ℕ :=
  ∑ p ∈ Finset.range (n+1), if p.Prime then padicValNat p size * Nat.log 2 p else 0

theorem abelian_eq (n size : ℕ) :
    abelian n size = ∑ p ∈ Finset.range (n+1), size.factorization p * Nat.log 2 p := by
  apply Finset.sum_congr rfl
  intro p _
  by_cases hp : p.Prime
  · rw [ite_eq_left hp,Nat.factorization_def _ hp,Nat.padicValNat_def]
  · rw [ite_eq_right hp,Nat.factorization_eq_zero_of_not_prime _ hp,zero_mul]

theorem abelian_mul (n : ℕ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    abelian n (a*b) = abelian n a + abelian n b := by
  simp only [abelian_eq,Nat.factorization_mul ha hb,Finsupp.add_apply,add_mul,Finset.sum_add_distrib]

theorem abelian_prime {n p : ℕ} (hp : p.Prime) (hle : p ≤ n) :
    abelian n p = Nat.log 2 p := by
  rw [abelian_eq,hp.factorization,Finset.sum_eq_single_of_mem p
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))]
  · simp
  · intro q _ hne
    rw [Finsupp.single_eq_of_ne hne,zero_mul]

theorem abelian_mass (G : Type) [Group G] [Finite G] [IsMulCommutative G]
    {n : ℕ} (hd : Nat.card G ∣ n.factorial) : abelian n (Nat.card G) = mass G := by
  rcases subsingleton_or_nontrivial G with _ | _
  · rw [Nat.card_unique,mass.zero,abelian_eq]
    simp
  obtain ⟨N,_,_⟩ := exists_simple_quotient G
  have hnt : N ≠ ⊤ := QuotientGroup.nontrivial_iff.mp inferInstance
  have hlt : Nat.card N < Nat.card G := by
    simpa using Subgroup.card_lt_of_lt (lt_top_iff_ne_top.mpr hnt)
  have := (QuotientGroup.mk'_surjective N).isMulCommutative
  have hp : (Nat.card (G ⧸ N)).Prime := Group.is_simple_iff_prime_card.mp inferInstance
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup N] at hd ⊢
  have hn := hp.dvd_factorial.mp ((dvd_mul_right _ _).trans hd)
  rw [abelian_mul _ Nat.card_pos.ne' Nat.card_pos.ne',abelian_prime hp hn,
    abelian_mass N ((dvd_mul_left _ _).trans hd),mass.quotient N,
    mass.prime (G := G ⧸ N) hp rfl,add_comm]
termination_by Nat.card G
decreasing_by exact hlt

end GI.Abelian.Heavy.Compute
