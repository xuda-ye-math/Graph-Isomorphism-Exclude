module

public import GIReduce.Bound.LogSquared.Wide.Stairs

@[expose] public section

/-!
# Reusing narrow requests

Only the proof of the width restriction changes. The input record,
reply type, quotient and answer predicate are identical. The original
class bound still controls every recursive call.
-/

set_option autoImplicit false
namespace GI.LogSquared.Wide
open GI.Faithful GI.Bound GI.Faithful.Ordinary
variable {d : ℕ} (w : ℕ) (r : Short d)

def lift : Short (width d w) where
  J := { r.J with classBound := r.J.classBound.increase (width_lower d w) }
  B := { r.B with classBound := r.B.classBound.increase (width_lower d w) }
  q := r.q
  positive := r.positive
  short := r.short.trans (width_lower d w)
  left := r.left
  right := r.right
  left_full := r.left_full
  right_full := r.right_full

theorem lift_class : Admissible (lift w r) d :=
  ⟨r.J.classBound,r.B.classBound,(original r).rows⟩

theorem lift_measure : (lift w r).measure = r.measure := rfl

theorem lift_good (z : r.Reply) : (lift w r).Good z ↔ r.Good z := Iff.rfl

namespace Stair
variable {w p : ℕ} {j : Internal d} {c : Rules} (F : Frame j) (hd : 5 ≤ d)
    (hc : c.prices.bits = Origin.bits w p) (hp : packetExponent ≤ (p+2)*42)
    (h : Fits F hd c)

include hc hp h in
theorem allowed : Allowed F c w (lift w (question F hd).pureTop) := by
  refine ⟨lift_class _ _,?_,?_,?_,?_⟩
  · rw [lift_measure,hc,Origin.bits,Monomial.eval]
    exact ((length F hd).trans (Nat.pow_le_pow_right (by have := j.min_measure; omega) hp)).trans
      (Nat.le_mul_of_pos_left _ (Nat.pow_pos (Scales.mk d).P_pos))
  · have ht := h.1
    rw [upper_eq,F.topCount_eq,F.meanCount_eq] at ht
    exact ht.trans (Nat.mul_le_mul_right _
      (Nat.add_le_add_right (Nat.add_le_add_left F.mean_bound _) _))
  · exact Nat.mul_pos (Nat.succ_pos _) (c.base.pos (by omega) (Nat.succ_pos _))
  intro ht
  change (question F hd).pureTop.J.logIndex ≤ _
  rw [index_eq]
  exact h.2 (by rw [F.topCount_eq,ht])

def packet (hc : c.prices.bits = Origin.bits w p) (hp : packetExponent ≤ (p+2)*42)
    (h : Fits F hd c) : Packet F c w :=
  ⟨_,allowed F hd hc hp h⟩

end Stair
end GI.LogSquared.Wide
