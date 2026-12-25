module

public import GIE.Flow.Spread

@[expose] public section

/-! # An integral bound on the fraction of a damaged color class -/

noncomputable section
namespace GIE.Flow

open Finset
open scoped Classical
variable {V : Type} {R : V → V → Prop}
variable {A B C S T U W X Y Z P Q : Finset V} {u v x y : V} {k t : ℕ}

def Loss (A S : Finset V) (t k : ℕ) := S.card * t ≤ k * A.card

namespace Loss

theorem mono (h : Loss A S t k) (e : U ⊆ S) : Loss A U t k :=
  (Nat.mul_le_mul_right t (card_le_card e)).trans h

theorem lift (h : Loss A S t k) {j : ℕ} (e : k ≤ j) : Loss A S t j :=
  Nat.le_trans h (Nat.mul_le_mul_right _ e)

theorem account (h : t ≤ A.card) : Loss A Z t Z.card := Nat.mul_le_mul_left _ h

theorem pass (h : Loss B T t k) (b : 0 < B.card) (e : S.card * B.card ≤ T.card * A.card) :
    Loss A S t k := by
  apply Nat.le_of_mul_le_mul_right _ b
  rw [Nat.mul_right_comm S.card,Nat.mul_right_comm k]
  apply (Nat.mul_le_mul_right t e).trans
  rw [Nat.mul_right_comm T.card]
  exact Nat.mul_le_mul_right _ h

variable [DecidableEq V]

theorem union (h : Loss A S t k) {j : ℕ} (e : Loss A T t j) : Loss A (S ∪ T) t (k+j) := by
  apply (Nat.mul_le_mul_right t (card_union_le S T)).trans
  rw [Nat.add_mul,Nat.add_mul]
  exact Nat.add_le_add h e

theorem spoil (h : Loss A (S ∩ A) t k) (b : t ≤ A.card) (Z : Finset V) :
    Loss A ((S ∪ Z) ∩ A) t (k+(Z ∩ A).card) := by
  rw [union_inter_distrib_right]
  exact h.union (account b)

end Loss

variable [DecidableEq V]

theorem Spread.pull (s : Spread R A B) (b : 0 < B.card)
    (f : ∀ x ∈ S ∩ A, ∀ y ∈ B, R x y → y ∈ T)
    (h : Loss B (T ∩ B) t k) : Loss A (S ∩ A) t k :=
  h.pass b (s _ inter_subset_right _ inter_subset_right
    fun x hx y hy a => mem_inter.mpr ⟨f x hx y hy a,hy⟩)

end GIE.Flow
