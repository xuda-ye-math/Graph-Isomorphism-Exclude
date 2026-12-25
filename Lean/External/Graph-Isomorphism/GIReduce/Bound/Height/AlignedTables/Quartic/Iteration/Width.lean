module

public import GIReduce.Bound.Height.AlignedTables.Quartic.Iteration.Fixed
public import GIReduce.Bound.Ordinary.Enlarge.Stage

@[expose] public section

/-!
# Uniform comparison count for the paired descent

The number of comparisons is quadratic in the sum of the two action
degrees, independently of the transcript. A fourth power of the current
stage allowance suffices for every ordinary frame.
-/

namespace GI.Faithful.Linked.Iteration

open GI.Bound GI.Simple GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame

def width (a : ℕ) := (Monomial.mk 0 4).substitute (Stage.degreePower a)

theorem count_quadratic (s n : ℕ) : count s n = 8 * (s+n)^2 + 3 := by
  unfold count fuel
  ring

theorem count_power {s n W : ℕ} (hw : 16 ≤ W) (hs : s ≤ W) (hn : n ≤ W) :
    count s n ≤ W^4 := by
  have hl := Nat.pow_le_pow_left (show s+n ≤ 2*W by omega) 2
  rw [Nat.mul_pow] at hl
  have hk := Nat.pow_le_pow_left hw 2
  rw [count_quadratic]
  calc
    _ ≤ 35 * W^2 := by omega
    _ ≤ W^2 * W^2 := Nat.mul_le_mul_right _ (by omega)
    _ = W^4 := by ring

theorem count_le {d a : ℕ} {j : Internal d} {F : Frame j}
    (ord : ExceptionalOrder.{0} d a) :
    count F.degree (F.markCount true) ≤ (width a).eval (Scales.mk d).P j.measure := by
  rw [width,Monomial.substitute_eval,Monomial.eval,pow_zero,one_mul]
  have h := Stage.measure_le (j := j) a
  exact count_power (j.min_measure.trans h) (F.degree_le.trans (j.degree_le_measure.trans h))
    (Stage.mark_le ord)

end GI.Faithful.Linked.Iteration
