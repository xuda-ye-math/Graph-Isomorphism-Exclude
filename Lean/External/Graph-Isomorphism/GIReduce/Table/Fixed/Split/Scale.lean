module

public import GIReduce.Table.Fixed.Split.Units

@[expose] public section

/-!
# A uniform polynomial for the cheap split branches

The enumeration threshold dominates the fourth power of the packet.
A traversal below it and all generator tests, including the final
normal closure, fit one monomial. Above it any additional work is
charged to the explicit one-element search.
-/

namespace GI.Tables.Fixed.SplitWork

open GI.Bound

variable {d k : ℕ} (x : ImageTask d k)

def threshold := (imageCap (k + 3)).eval (Scales.mk d).P x.N

theorem fourth : x.N ^ 4 ≤ threshold x := by
  have h := x.min_size
  exact le_trans (Nat.pow_le_pow_right (by omega : 0 < x.N) (show 4 ≤ k + 3 + 1 by omega))
    (Nat.le_mul_of_pos_left _ (pow_pos (Scales.mk d).P_pos _))

theorem packet : x.N ≤ threshold x := (Nat.le_self_pow (by decide) _).trans (fourth x)

theorem lower : 16 ≤ threshold x := x.min_size.trans (packet x)

theorem two : 2 ≤ threshold x := le_trans (by decide) (lower x)

theorem degree : x.b ≤ threshold x := x.rows.trans (packet x)

theorem working_le : working x.b ≤ threshold x ^ 7 := by
  have h := two x
  have h₁ := Size.one (show 1 ≤ threshold x by omega)
  have hb := Nat.pow_le_pow_left (degree x) 2
  exact Size.plus h (Size.plus h hb (Size.mul (Size.mul (Size.one h) hb) hb)) h₁

theorem probe_le : probe x.b ≤ threshold x ^ 12 := by
  have h := two x
  have h₀ := lower x
  have h₁ := Size.one (show 1 ≤ threshold x by omega)
  have hb := Nat.pow_le_pow_left (degree x) 2
  exact Size.plus h (Size.plus h (Size.mul (Size.plus h hb h₁) (working_le x)) hb)
    (Size.one (show 6 ≤ threshold x by omega))

variable (U : Node x)

theorem initial_le : initial x.b U.seeds.length ≤ threshold x ^ 18 := by
  have h := two x
  have h₀ := lower x
  have ht := U.seeds_length.trans (Size.plus h (Nat.pow_le_pow_left (degree x) 2)
    (Nat.pow_le_pow_left (degree x) 4))
  exact Size.mul (Size.plus h ht (Size.one (show 5 ≤ threshold x by omega))) (probe_le x)

theorem enum_le {m : ℕ} (hm : m ≤ threshold x) :
    enumeration x.b m U.gens.length ≤ threshold x ^ 17 := by
  have h := two x
  have hu := U.length.trans (Nat.pow_le_pow_left (degree x) 2)
  exact Size.plus h (PrimitiveCost.reserve h hm (Size.up h hu (by decide)))
    (Size.mul (Size.one hm) (probe_le x))

def cost (k e : ℕ) := (PrimitiveCost.power (imageCap (k + 3)) 19).product ⟨0,e⟩

theorem cost_eq (e : ℕ) :
    (cost k e).eval (Scales.mk d).P x.N = threshold x ^ 19 * x.N ^ e := by
  rw [cost, Monomial.product_eval, PrimitiveCost.power_eval]
  simp only [threshold, Monomial.eval, Nat.pow_zero, Nat.one_mul]

theorem cheap_le (e : ℕ) : U.baseFee e ≤ (cost k e).eval (Scales.mk d).P x.N := by
  rw [cost_eq, Node.baseFee]
  exact Nat.mul_le_mul_right _ (Size.up (two x) (initial_le x U) (by decide))

theorem all_le (B : Node x) (e : ℕ) (h : B.width U ≤ threshold x) :
    U.baseFee e + B.enumFee U e ≤ (cost k e).eval (Scales.mk d).P x.N := by
  rw [Node.combined, cost_eq]
  exact Nat.mul_le_mul_right _ (Size.plus (two x) (initial_le x U) (enum_le x U h))

end GI.Tables.Fixed.SplitWork
