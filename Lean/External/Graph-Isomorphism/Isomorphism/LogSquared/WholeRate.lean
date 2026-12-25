module

public import Isomorphism.LogSquared.WholePlan
public import Isomorphism.LogSquared.TableEngine

@[expose] public section

/-!
# The external intersection price on compact packets
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Whole
open GI.Faithful GI.Bound GI.LogSquaredBudget
variable {d a b c e f g k : ℕ} {p : Parameters}
    (T : GI.Enumeration.Passes p d) (hd : 5 ≤ d)
    (D : Direct (cutoff p.domains))

def treeA (p : Parameters) (a f g fee : ℕ) := Pass.workA p a f g + fee
def treeB (p : Parameters) (b c e g k : ℕ) :=
  Pass.workB p b c g + (c+e*k) + 1 + 1 + 4*(2*(c+e*k))

def priceA (p : Parameters) (a f g fee : ℕ) := f + (0 + treeA p a f g fee)
def priceB (p : Parameters) (b c e g k : ℕ) :=
  g + (k + (childPower p + 2) * treeB p b c e g k) + 1

variable (price : Pass.Priced T a b c e f g k) (ok : T.Correct)

include price ok in
theorem charged (j : Internal d) (hj : j.Compact) :
    cost T hd D j ≤ LogSquaredBudget (priceA p a f g D.fee)
      (priceB p b c e g k) (d+j.measure) d := by
  obtain ⟨hw,hc,hz⟩ := price.whole j hj (answer T hd D j)
  have hw' : (T.whole j).localCost (answer T hd D j) ≤ LogSquaredBudget f g (d+j.measure) d := by
    rw [LogSquaredBudget.scale] at hw ⊢
    exact hw.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  have hn : ((T.whole j).requests (answer T hd D j)).length ≤
      LogSquaredBudget 0 k (d+j.measure) d := by
    simp only [LogSquaredBudget,zero_mul,pow_zero,one_mul]
    exact hc.trans (Nat.pow_le_pow_left (by have := j.degree_le_measure; omega) _)
  refine sum hw' ((Query.map_sum_le _ _ _ ?_).trans (product hn
    (le_refl (LogSquaredBudget (treeA p a f g D.fee)
      ((childPower p + 2) * treeB p b c e g k) (d+j.measure) d))))
  intro y hy
  exact (Pass.closed T hd price ok D y.val).2.2.trans
    (lift_rate (child j (hz y hy)))

theorem packet {s m : ℕ} (hs : s ≤ m) (ht : d ≤ m) {j : Internal d}
    (hj : Matching.Reached d s j) : d+j.measure ≤ (m+2)^11 := by
  have h : d+d*s+d+2 ≤ (m+2)^2 := by nlinarith [Nat.mul_le_mul ht hs]
  have hm : j.measure ≤ (m+2)^10 := hj.packet.trans ((Nat.pow_le_pow_left h 5).trans_eq (pow_mul (m+2) 2 5).symm)
  have hd' : d ≤ (m+2)^10 := (by omega : d ≤ m+2).trans (Nat.le_self_pow (by decide) _)
  rw [pow_succ]
  exact (by omega : d+j.measure ≤ (m+2)^10*2).trans (Nat.mul_le_mul_left _ (by omega))

include price ok in
theorem reached {s m : ℕ} (hs : s ≤ m) (ht : d ≤ m) (j : Internal d)
    (hj : Matching.Reached d s j) :
    cost T hd D j ≤ LogSquaredBudget (priceA p a f g D.fee)
      (13 * priceB p b c e g k) m d :=
  (charged T hd D price ok j hj.compact).trans (lift_rate (packet hs ht hj))

end GI.LogSquared.Whole
end
