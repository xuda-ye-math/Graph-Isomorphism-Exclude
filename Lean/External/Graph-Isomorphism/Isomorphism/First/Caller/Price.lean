module

public import Isomorphism.First.Caller.Kernel

@[expose] public section

/-!
# Accounting for the retained header

The table block is allowed to charge in the actual table packet length.
The existing fourteenth-power estimate converts this to the graph
packet length without charging any service call twice.
-/

namespace GI.Graph.FirstPlans.Frame.Kernel

def factor (A b : ℕ) := (A+44)*8^(14*max b 1)
def power (b : ℕ) := 14*max b 1

private theorem offset (x y e : ℕ) :
    x^(e+1)+y ≤ (x+y)^(e+1) := by
  rw [Nat.pow_succ,Nat.pow_succ,Nat.mul_add]
  by_cases h : 0 < x+y
  · exact Nat.add_le_add
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_add_right x y) _))
      (Nat.le_mul_of_pos_left _ (Nat.pow_pos h))
  have : y = 0 := by omega
  subst y
  simp

theorem bound {n l h d m a b c A t : ℕ} (hl : 16+l ≤ (16+n)^14) (hh : h ≤ l)
    (ha : a ≤ 39*l+12) (hb : b ≤ A*(l+2+d+m)^t) (hc : c ≤ 5*h+1) :
    1+a+(1+b+c) ≤ factor A t * (n+2+d+m)^power t := by
  have hj : l+2+d+m ≤ (8*(n+2+d+m))^14 := by
    apply le_trans _ (Nat.pow_le_pow_left
      (by omega : 16+n+(d+m) ≤ 8*(n+2+d+m)) 14)
    apply le_trans _ (offset (16+n) (d+m) 13)
    change _ ≤ (16+n)^14+(d+m)
    omega
  have ht : 0 < l+2+d+m := by omega
  have hb' := hb.trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right ht (le_max_left t 1)))
  have hn : l+2+d+m ≤ (l+2+d+m)^max t 1 :=
    Nat.le_self_pow (by omega) _
  have hm : 1+a+(1+b+c) ≤ (A+44)*(l+2+d+m)^max t 1 := by
    rw [Nat.add_mul]
    omega
  apply (hm.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hj _))).trans
  rw [← pow_mul,Nat.mul_pow,← Nat.mul_assoc]
  exact le_rfl

end GI.Graph.FirstPlans.Frame.Kernel
