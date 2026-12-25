module

public import GITheory.Bound.Cost.Polynomial

@[expose] public section

/-!
# Transporting monomial bounds between two parameter scales

An estimate valid for every input size from 16 onwards forces the
left size exponent to be no larger than the right one. At size 16
the spare factor can be absorbed into the parameter coefficient.
This comparison respects the maximum used by the pooled prices.
-/

namespace GI.Quartic.Exact.Funding

open GI.Bound

def cover (q : Monomial) : Monomial := ⟨q.param + 4*q.size,q.size⟩

structure Below (T U : ℕ) (p q : Monomial) : Prop where
  coeff : T ^ p.param ≤ U ^ q.param
  size : p.size ≤ q.size

namespace Below

variable {T U n : ℕ} {p q a b : Monomial}

theorem from_eval (ht : 0 < T) (hu : 2 ≤ U)
    (h : ∀ n, 16 ≤ n → p.eval T n ≤ q.eval U n) :
    Below T U p (cover q) := by
  constructor
  · calc
      T ^ p.param ≤ p.eval T 16 := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
      _ ≤ q.eval U 16 := h 16 le_rfl
      _ ≤ U ^ (cover q).param := by
        rw [cover,Monomial.eval,Nat.pow_add,Nat.pow_mul]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
          (show 16 ≤ U^4 from Nat.pow_le_pow_left hu 4) _)
  · change p.size ≤ q.size
    apply Nat.le_of_not_gt
    intro he
    let x := 16 + U^q.param
    have h₁ : 16 ≤ x := Nat.le_add_right _ _
    have hx : 0 < x := (by decide : 0 < 16).trans_le h₁
    have h₂ : U^q.param < x := by unfold x; omega
    apply (not_lt_of_ge (h x h₁))
    calc
      q.eval U x < x * x ^ q.size := Nat.mul_lt_mul_of_pos_right h₂ (Nat.pow_pos hx)
      _ = x ^ (q.size + 1) := by rw [Nat.pow_succ,Nat.mul_comm]
      _ ≤ x ^ p.size := Nat.pow_le_pow_right hx he
      _ ≤ p.eval T x := Nat.le_mul_of_pos_left _ (Nat.pow_pos ht)

theorem same (h : T ≤ U) (p : Monomial) : Below T U p p :=
  ⟨Nat.pow_le_pow_left h _,le_rfl⟩

theorem eval (h : Below T U p q) (hn : 0 < n) : p.eval T n ≤ q.eval U n :=
  Nat.mul_le_mul h.coeff (Nat.pow_le_pow_right hn h.size)

theorem plus (h : Below T U p q) (g : Below T U a b) (hu : 0 < U) :
    Below T U (p.plus a) (q.plus b) := by
  constructor
  · change T ^ (max p.param a.param) ≤ U ^ (max q.param b.param)
    rcases le_total p.param a.param with hp|hp
    · rw [max_eq_right hp]
      exact g.coeff.trans (Nat.pow_le_pow_right hu (le_max_right _ _))
    · rw [max_eq_left hp]
      exact h.coeff.trans (Nat.pow_le_pow_right hu (le_max_left _ _))
  · exact Nat.succ_le_succ (show max p.size a.size ≤ max q.size b.size by
      have := h.size
      have := g.size
      omega)

theorem product (h : Below T U p q) (g : Below T U a b) :
    Below T U (p.product a) (q.product b) := by
  refine ⟨?_,Nat.add_le_add h.size g.size⟩
  rw [Monomial.product,Monomial.product,Nat.pow_add,Nat.pow_add]
  exact Nat.mul_le_mul h.coeff g.coeff

theorem substitute (h : Below T U p q) (g : Below T U a b) (hu : 0 < U) :
    Below T U (p.substitute a) (q.substitute b) := by
  refine ⟨?_,Nat.mul_le_mul g.size h.size⟩
  rw [Monomial.substitute,Monomial.substitute,Nat.pow_add,Nat.pow_add,Nat.pow_mul,Nat.pow_mul]
  exact Nat.mul_le_mul h.coeff ((Nat.pow_le_pow_left g.coeff _).trans
    (Nat.pow_le_pow_right (Nat.pow_pos hu) h.size))

end Below
end GI.Quartic.Exact.Funding
