module

public import GIReduce.Bound.LogSquared.Listed.Index
public import GITheory.Bound.Cyclic.Separate
public import GITheory.Vector.Affine.Digit.Powers
public import Mathlib.NumberTheory.Chebyshev

@[expose] public section

/-! # Packing a nontrivial cyclic kernel without a separate sweep

The order of its generator divides the order of a lifted permutation.
Every prime power in that order is at most the size of the permutation
domain. Only primes at most the class parameter can survive in the image.
-/

set_option autoImplicit false
namespace GI.LogSquared.Listed
open GI.Faithful

theorem period_dvd {n N : ℕ} (hn : n ≤ N) (σ : Equiv.Perm (Fin n)) :
    orderOf σ ∣ Nat.lcmUpto N := by
  apply orderOf_dvd_iff_pow_eq_one.mpr
  apply Equiv.ext
  intro i
  rw [Equiv.Perm.coe_pow]
  apply Function.isPeriodicPt_iff_minimalPeriod_dvd.mpr
  obtain ⟨lo,hi,_⟩ := Powers.period (σ := σ) i
  exact Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr ⟨lo,hi.trans hn⟩)

theorem smooth_order {n d N : ℕ} (hn : n ≠ 0) (hN : 0 < N)
    (hl : n ∣ Nat.lcmUpto N) (hp : ∀ p : ℕ, p.Prime → p ∣ n → p ≤ d) :
    n ≤ N ^ (d+1) := by
  have hfac := (Nat.factorization_le_iff_dvd hn (Nat.lcmUpto_ne_zero N)).mpr hl
  have hs : n.primeFactors ⊆ Finset.range (d+1) := by
    intro p h
    obtain ⟨h₁,h₂,_⟩ := Nat.mem_primeFactors.mp h
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hp p h₁ h₂))
  calc
    n = ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
      (Nat.prod_factorization_pow_eq_self hn).symm
    _ ≤ ∏ _p ∈ n.primeFactors, N := by
      refine Finset.prod_le_prod ?_
      intro p h
      have prime := (Nat.mem_primeFactors.mp h).1
      have hex := hfac p
      rw [Nat.factorization_lcmUpto N prime] at hex
      exact (Nat.pow_le_pow_right prime.pos hex).trans (Nat.pow_log_le_self p hN.ne')
    _ = N ^ n.primeFactors.card := Finset.prod_const _
    _ ≤ N ^ (d+1) := Nat.pow_le_pow_right hN
      ((Finset.card_le_card hs).trans_eq (Finset.card_range _))

variable {d N : ℕ} (J : TopBase d)

theorem smooth_kernel (hn : J.degree ≤ N) (hN : 0 < N) :
    Nat.card J.subgroup ≤ N ^ (d+1) := by
  obtain ⟨a,ha⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := J.subgroup)
  obtain ⟨x,hx⟩ := J.cover.project_surjective a.val
  have he : Nat.card J.subgroup ∣ orderOf x.val := by
    rw [Subgroup.orderOf_coe,← ha,← Subgroup.orderOf_coe a,← hx]
    exact orderOf_map_dvd J.cover.project x
  exact smooth_order Nat.card_pos.ne' hN (he.trans (period_dvd hn x.val))
    (fun _ => GI.Vector.Affine.Digit.prime_le (J.classBound.subgroup J.subgroup))

end GI.LogSquared.Listed
