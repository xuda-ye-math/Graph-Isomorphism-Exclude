module

public import GITheory.Vector.Recursion.Total

@[expose] public section

/-!
# Separate the auxiliary and recursive counts

The local exponent includes all three kinds of entry work, the outer
table and the final restoration. Only one kind of entry work is used
in the separate bound on branching.
-/

namespace GI.Selection

variable {m D d t n b a l u v : ℕ}

theorem three (k : ℕ) (ha : a ≤ 2^k) (hu : u ≤ 2^k) (hv : v ≤ 2^k) :
    a+u+v ≤ 2^(k+2) := by
  rw [pow_add]
  omega

def rowLog (D d t l : ℕ) := 30*D + 2*(d+t)+t^2+l+12

theorem row_estimate (hb : b ≤ D) (ha : a ≤ 2*(d+t)+t^2) (l : ℕ) :
    48^b * 2^a + 48^b * 2^l + 48^b * (2^(24*b+9)+1) ≤ 2^rowLog D d t l := by
  have h : 48^b ≤ 2^(6*b) := (Nat.pow_le_pow_left (by decide : 48 ≤ 2^6) _).trans_eq
    (pow_mul 2 6 b).symm
  have hp : 2^(24*b+9)+1 ≤ 2^(24*b+10) := by
    have : 0 < 2^(24*b+9) := Nat.pow_pos (by decide)
    rw [show 24*b+10 = 24*b+9+1 by omega,pow_succ 2 (24*b+9)]
    omega
  let k := 30*D + 2*(d+t)+t^2+l+10
  have he (r : ℕ) (hr : 6*b+r ≤ k) : 48^b*2^r ≤ 2^k :=
    (Nat.mul_le_mul_right _ h).trans ((pow_add 2 _ _).symm.le.trans
      (Nat.pow_le_pow_right (by decide) hr))
  exact three k (he _ (by unfold k; omega)) (he _ (by unfold k; omega))
    ((Nat.mul_le_mul_left _ hp).trans (he _ (by unfold k; omega)))

theorem work_estimate (hn : n ≤ D) (hm : m ≤ 2^D)
    (hu : u ≤ m^2 * 2^rowLog D d t l + 2^(20*n+7))
    (hv : v ≤ 2^(245*n+1)) : u+v ≤ 2^workLog D d t l := by
  let k := 245*D+2*d+2*t+t^2+l+12
  refine (Nat.add_le_add hu hv).trans (three k ?_ ?_ ?_)
  · apply (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hm _)).trans
    rw [← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold k rowLog; omega)
  · exact Nat.pow_le_pow_right (by decide) (by unfold k; omega)
  · exact Nat.pow_le_pow_right (by decide) (by unfold k; omega)

end GI.Selection
