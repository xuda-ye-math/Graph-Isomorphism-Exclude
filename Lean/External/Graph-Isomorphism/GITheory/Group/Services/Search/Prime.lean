module

public import GITheory.Group.Services.Search.PieceAlgorithm
public import Mathlib.Data.Nat.Prime.Factorial

@[expose] public section

/-!
# Prime-order elements by a bounded search

An element order can be exponential in the permutation degree. Its
prime divisors are all at most the degree. Compute the order using a
stabilizer chain, test only these small candidates, then raise to the
cofactor by repeated squaring.
-/

namespace GI.Service

open Subgroup

variable {G X : Type*} [Group G]

def binaryPow (g : G) : ℕ → G :=
  Nat.binaryRec (motive := fun _ => G) 1 (fun b _ x => if b then x*x*g else x*x)

theorem binaryPow_eq (g : G) (n : ℕ) : binaryPow g n = g ^ n := by
  induction n using Nat.binaryRec with
  | zero => rw [binaryPow,Nat.binaryRec_zero,pow_zero]
  | bit b n ih =>
    unfold binaryPow at *
    rw [Nat.binaryRec_eq b n (Or.inl (by simp)),ih]
    cases b
    · simp [two_mul,pow_add]
    · simp [two_mul,pow_add]

def nonidentity [DecidableEq G] (s : List G) (hn : listGroup s ≠ ⊥) : {g : G // g ≠ 1} := by
  have he : ∃ g ∈ s, g ≠ 1 := by
    by_contra! h
    exact hn ((trivial_iff _).mp (by simpa [trivial] using h))
  let g := pick s (fun g => g ≠ 1) he
  exact ⟨g.val,g.property.2⟩

namespace Domain

variable [Fintype X] [DecidableEq X] (D : Domain G X)

def period (g : G) := D.order [g]

theorem period_eq (g : G) : D.period g = orderOf g := by
  rw [period,D.order_eq,← Nat.card_zpowers,zpowers_eq_closure]
  simp [listGroup]

theorem period_le (g : G) : D.period g ≤ 2 ^ (Fintype.card X ^ 2) := by
  have : Finite G := Finite.of_injective _ D.faithful
  rw [period_eq,pow_two,← Nat.card_eq_fintype_card]
  exact (Nat.le_of_dvd Nat.card_pos (orderOf_dvd_natCard g)).trans
    (card_le_degree_pow D.ρ D.faithful)

def primeOrder (g : G) (hg : g ≠ 1) : {a : G // (orderOf a).Prime} := by
  have : Finite G := Finite.of_injective _ D.faithful
  let m := D.period g
  have he : m = orderOf g := D.period_eq g
  have h : ∃ p ∈ List.range (Fintype.card X + 1), Nat.Prime p ∧ p ∣ m := by
    have hp := Nat.minFac_prime (show m ≠ 1 from fun hm =>
      hg (orderOf_eq_one_iff.mp (he.symm.trans hm)))
    refine ⟨m.minFac,List.mem_range.mpr (Nat.lt_succ_of_le ?_),hp,Nat.minFac_dvd m⟩
    have ht := (Nat.minFac_dvd m).trans ((he ▸ orderOf_dvd_natCard g : m ∣ Nat.card G).trans
      (card_dvd_of_injective D.ρ.toPerm D.faithful))
    rw [Nat.card_perm,Nat.card_eq_fintype_card] at ht
    exact hp.dvd_factorial.mp ht
  let p := pick _ _ h
  refine ⟨binaryPow g (m/p.val),?_⟩
  have hdiv : p.val ∣ orderOf g := dvd_trans p.property.2.2 (dvd_of_eq he)
  rw [binaryPow_eq,congrArg (fun t => t / p.val) he,orderOf_pow_orderOf_div (orderOf_pos g).ne' hdiv]
  exact p.property.2.1

end Domain
end GI.Service
