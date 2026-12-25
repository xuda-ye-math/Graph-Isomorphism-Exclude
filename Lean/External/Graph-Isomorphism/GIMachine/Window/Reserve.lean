module

public import GIMachine.Window.Reorder
public import GIReduce.Bound.Window.Actual.Charge

@[expose] public section

/-!
# Paying for restoration from the local reserve

The uncompressed list has at most four times the fourth power of the
original degree many rows. The complete compression estimate fits
under the twelfth power already charged at the direct node. This
prevents any increase in the compiler's exponent.
-/

namespace GI.RAM.Window

open GI.Faithful GI.Faithful.Window

theorem degree_square (n : ℕ) : (n+1)^2 ≤ 2*(16+n*n) := by
  nlinarith [Nat.zero_le n,Nat.le_self_pow (by decide : 2 ≠ 0) n,
    Nat.mul_le_mul_right 2 (Nat.le_self_pow (by decide : 2 ≠ 0) n)]

theorem count_square (n : ℕ) : 2*(n*n)*(2*(n*n))+1 ≤ 4*(16+n*n)^2 := by
  ring_nf
  omega

theorem reserve_arithmetic (n : ℕ) :
    Compact.estimate n (2*(n*n)*(2*(n*n))) ≤ (16+n*n)^12 := by
  have h₆ : (n+1)^6 ≤ (2*(16+n*n))^3 := by
    have h := Nat.pow_le_pow_left (degree_square n) 3
    rw [← pow_mul] at h
    exact h
  have he := Nat.mul_le_mul (Nat.mul_le_mul_left 300 h₆)
    (Nat.pow_le_pow_left (count_square n) 2)
  apply he.trans
  have hh : 38400 ≤ (16+n*n)^5 :=
    (by decide : 38400 ≤ 16^5).trans (Nat.pow_le_pow_left (Nat.le_add_right _ _) _)
  calc
    _ = 38400 * (16+n*n)^7 := by ring
    _ ≤ (16+n*n)^5 * (16+n*n)^7 := Nat.mul_le_mul_right _ hh
    _ = _ := (pow_add _ 5 7).symm

variable {d : ℕ} (x : Input d) (e : ℕ)

def spent := (GI.Faithful.Window.apply Bridge.algorithm e x).2

theorem reserve : (task x).size ^ 12 ≤ spent x e := Actual.power_le Bridge.algorithm e x

theorem minimum : 16 ≤ spent x e := (task x).small.trans (Actual.size_le Bridge.algorithm e x)

theorem compact_bound :
    Compact.estimate x.degree (2*(task x).n*(2*(task x).n)) ≤ spent x e :=
  (reserve_arithmetic x.degree).trans (reserve x e)

theorem projection_bound : (task x).size^21 ≤ (spent x e)^120 := by
  have hu := Nat.pow_le_pow_left (reserve x e) 2
  rw [← pow_mul] at hu
  have hs : 0 < (task x).size := (by decide : 0 < 16).trans_le (task x).small
  have hh : 0 < spent x e := (by decide : 0 < 16).trans_le (minimum x e)
  exact (Nat.pow_le_pow_right hs (by decide : 21 ≤ 12*2)).trans
    (hu.trans (Nat.pow_le_pow_right hh (by decide)))

theorem transfer_bound : 5*x.degree+1 ≤ (spent x e)^120 := by
  have ht := Projection.degree_bound x
  have hh := (task x).small
  have hs : 5*x.degree + 1 ≤ (task x).size^2 := by
    have := Nat.mul_le_mul (show 5 ≤ (task x).size by omega) ht
    rw [sq]
    omega
  exact hs.trans ((Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 21)).trans
    (projection_bound x e))

theorem solve_bound : (charge (task x))^120 ≤ (spent x e)^120 :=
  Nat.pow_le_pow_left (Actual.setup_le Bridge.algorithm e x) _

end GI.RAM.Window
