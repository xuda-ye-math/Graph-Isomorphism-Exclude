module

public import GIE.Positions.Numbers
public import Mathlib.GroupTheory.Index
public import GIE.Positions.Characters

@[expose] public section

/-! # Intersecting small-index tests and charging a product of widths -/

noncomputable section
namespace GIE.Positions

open GI GI.FiniteAlgebra GI.Vector.Coordinates Module
variable {K G T V : Type} [Field K] [Group G] [Group T] [AddCommGroup V] [Module K V]

variable {I : Type} [Fintype I] {w : I → ℕ} {r : ℕ}

theorem intersection (P : I → G → Prop) (p : I → ℕ)
    (h : ∀ i, ∃ H : Subgroup G, H.index ≤ p i ∧ ∀ g ∈ H, P i g) :
    ∃ H : Subgroup G, H.index ≤ ∏ i, p i ∧ ∀ g ∈ H, ∀ i, P i g := by
  choose H hH e using h
  exact ⟨⨅ i, H i, (Subgroup.index_iInf_le H).trans (Finset.prod_le_prod fun i _ => hH i),
    fun g hg i => e i g ((iInf_le H i) hg)⟩

theorem each (h : ∀ i, 0 < w i) (p : ∏ i, w i ≤ 2^r) (i : I) : w i ≤ 2^r :=
  (Finset.single_le_prod (fun i _ => h i) (Finset.mem_univ i)).trans p

theorem population (h : ∀ i, 2 ≤ w i) (p : ∏ i, w i ≤ 2^r) : Nat.card I ≤ r := by
  rw [Nat.card_eq_fintype_card]
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  simpa only [Finset.prod_const,Finset.card_univ] using
    (Finset.prod_le_prod (s := Finset.univ) fun i _ => h i).trans p

theorem budget_product {d : I → ℕ}
    (s : Nat.card I ≤ r) (p : ∏ i, w i ≤ 2^r) (q : ∏ i, d i ≤ 2^r)
    (a b : ℕ) : (∏ i, w i^a * d i^b * Nat.card I) ≤ (2^r)^(a+b+r) := by
  have h : Nat.card I ≤ 2^r := s.trans (Nat.lt_pow_self (by decide : 1 < 2)).le
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,Finset.prod_pow,Finset.prod_pow,
    Finset.prod_const,Finset.card_univ,← Nat.card_eq_fintype_card,pow_add,pow_add]
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left p _) (Nat.pow_le_pow_left q _))
    ((Nat.pow_le_pow_left h _).trans (Nat.pow_le_pow_right (Nat.pow_pos (by decide)) s))

end GIE.Positions
