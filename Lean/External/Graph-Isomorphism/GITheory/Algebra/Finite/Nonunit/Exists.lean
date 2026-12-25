module

public import GITheory.Algebra.Finite.Nonunit.Trace

@[expose] public section

/-!
# Existence and degree of the first twist

For a proper self-centralizing field there must be a nonzero
intertwiner with positive exponent below the extension degree.
The least such exponent divides the degree if its witness is a unit.
-/

namespace GI.FiniteAlgebra.Nonunit

open Module

variable {K L B : Type*} [Field K] [Field L] [Algebra K L] [Ring B] [Algebra K B]
  (φ : L →ₐ[K] B)

variable [Finite K] [Finite L]

def Active (i : ℕ) : Prop := ∃ x : B, x ≠ 0 ∧ Twist φ i x

theorem active (hm : Maximal φ) (hp : ¬ Function.Surjective φ) :
    ∃ i, 0 < i ∧ i < finrank K L ∧ Active φ i := by
  by_contra! h
  have hs (y : B) : (∑ i ∈ Finset.range (finrank K L), component φ i y) = component φ 0 y := by
    refine Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr finrank_pos) ?_
    intro i hi he
    by_contra hn
    exact h i (Nat.pos_of_ne_zero he) (Finset.mem_range.mp hi)
      ⟨component φ i y,hn,component_twist _ _ _⟩
  apply hp
  intro y
  apply hm
  have he := aggregate φ y
  rw [hs y,hs 1,constant,mul_neg,mul_one] at he
  have ht := component_twist φ 0 y
  rw [he,zero_iff] at ht
  rw [zero_iff]
  intro a
  simpa only [neg_mul,mul_neg,neg_inj] using ht a

variable {φ} {i : ℕ}

theorem minimal_dvd [Nontrivial B] {u : Bˣ} (hi : 0 < i) (h : Twist φ i (u : B))
    (hu : ∀ j, 0 < j → j < i → ¬ Active φ j) : i ∣ finrank K L := by
  apply Nat.dvd_of_mod_eq_zero
  by_contra he
  let e := finrank K L
  have hm : Twist φ (i*(e/i)) (↑(u^(e/i)) : B) := by
    rw [Units.val_pow_eq_pow_val]
    exact h.power _
  have ht := hm.inverse (Nat.div_add_mod e i)
  exact hu _ (Nat.pos_of_ne_zero he) (Nat.mod_lt e hi)
    ⟨_,Units.ne_zero _,ht⟩

end GI.FiniteAlgebra.Nonunit
