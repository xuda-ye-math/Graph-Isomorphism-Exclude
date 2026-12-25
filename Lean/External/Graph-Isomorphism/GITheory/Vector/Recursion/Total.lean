module

public import GITheory.Vector.Weights.Mass
public import GITheory.Vector.Recursion.Product

@[expose] public section

/-!
# Initial value of the recursive bound

The full group potential is bounded just once at the root. Its
square contributes an exponent linear in the original degree.
-/

namespace GI.Selection

variable {D p c n d : ℕ}

def nodeFactor (c : ℕ) := 583+c*(1+kindFactor)

theorem root_exponent (h : D ≤ n) (c d : ℕ) :
    D + (291*D)*2 + c*(n+kindFactor*d) ≤ nodeFactor c * (n+d) := by
  rw [nodeFactor,add_mul,mul_assoc c,add_mul 1,one_mul]
  exact Nat.add_le_add (by omega)
    (Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.le_add_right _ _)
      (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))))

theorem root_estimate {a b : ℕ} (hp : p ≤ 2^(291*D)) (hd : D ≤ n)
    (ha : a ≤ n+kindFactor*d) :
    (D+1) * (p^2 * 2^(c * (b * a))) ≤ 2^(nodeFactor (c*b)*(n+d)) := by
  refine (Nat.mul_le_mul (Binary.succ_le_pow _)
    (Nat.mul_le_mul (Nat.pow_le_pow_left hp _) (le_refl _))).trans ?_
  rw [← pow_mul,← pow_add,← pow_add,← add_assoc,← mul_assoc c]
  exact Nat.pow_le_pow_right (by decide) ((Nat.add_le_add_left
    (Nat.mul_le_mul_left _ ha) _).trans (root_exponent hd _ _))

def workLog (D d t l : ℕ) := 245*D+2*d+2*t+t^2+l+14

def workFactor (c : ℕ) := 261+(200000+100000^2+c)*(2^(4^2)*4)

theorem work_exponent (s : Scales) (hd : 2 ≤ s.d) (hn : D ≤ n) {t : ℕ}
    (ht : t ≤ 100000*s.r^2) (c : ℕ) :
    workLog D s.d t (c*s.r^4) ≤ workFactor c * (n+s.d) := by
  have h₂ : t^2 ≤ 100000^2*s.r^4 := by
    simpa only [mul_pow,← pow_mul] using Nat.pow_le_pow_left ht 2
  have h₁ : t ≤ 100000*s.r^4 := ht.trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right s.r_pos (by decide)))
  rw [workLog,workFactor,add_mul,mul_assoc (200000+100000^2+c)]
  have h := (s.r_pow_le hd 4).trans (Nat.mul_le_mul_left _ (Nat.le_add_left _ n))
  refine le_trans ?_ (Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _)
  rw [add_mul (200000+100000^2),add_mul 200000]
  omega

end GI.Selection
