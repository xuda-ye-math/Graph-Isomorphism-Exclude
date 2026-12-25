module

public import GIReduce.Vector.Homogeneous.Quartic.Enlarged.Width

@[expose] public section

/-!
# Transferring a raised top and two mark rows at once

The top logarithm and both marked words are paid from one copy of
the enlarged root scale. The degree estimate uses the entire mixed
domain before the logarithmic substitution at the root.
-/

namespace GI.Faithful.Linked.Panel

open GI.Bound GI.Simple GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
  GI.Faithful.Ordinary.Frame.Stage

variable {d a k w e : ℕ} {j : Internal d} {R : Frame j} {p : Monomial}

private theorem scale_increase (R : Frame j) (e : ℕ) :
    R.scale + CurrentTop.parameter d j.measure ^ e ≤
      R.scale * (Raised.increase e).eval (Scales.mk d).P (Nat.clog 2 j.measure + 1) := by
  apply le_trans _ (Nat.mul_le_mul_left _ (Raised.increase_eval j e))
  rw [Nat.mul_add,mul_one]
  exact Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) _

theorem reached_cost {z : ℕ} (ha : 126 ≤ a) (hl : j.measure ≤ p.eval (Scales.mk d).P j.measure)
    (hk : k ≤ (p.eval (Scales.mk d).P j.measure)^(13*12))
    (hw : w ≤ (R.maxLog + 1) * (Scales.mk d).P^(33+a))
    (ht : z ≤ R.topLog + CurrentTop.parameter d j.measure ^ e) :
    z + w * Nat.clog 2 ((k*w)*(k*w)) + w * Nat.clog 2 ((k*w)*(k*w)) ≤
      R.scale * (Raised.ambient p (reserve a) e).eval (Scales.mk d).P (Nat.clog 2 j.measure+1) := by
  let L := p.eval (Scales.mk d).P j.measure
  let W := R.scale * (Raised.increase e).eval (Scales.mk d).P (Nat.clog 2 j.measure + 1)
  have hW := scale_increase R e
  have hz : z ≤ W := ht.trans ((Nat.add_le_add_right
    (show R.topLog ≤ R.scale by unfold Frame.scale; omega) _).trans hW)
  have hm : R.maxLog + 1 ≤ W := (show R.maxLog+1 ≤ R.scale by unfold Frame.scale; omega).trans
    ((Nat.le_add_right _ _).trans hW)
  have hn := (reached_degree ha hl hk hw).2
  have hx := (squarePower a).log_substitute (Scales.mk d) (N := L)
    ((Nat.mul_le_mul hn hn).trans_eq
      (Monomial.product_eval (degreePower a) (degreePower a) _ _).symm)
  rw [← show sparseExponent a 0 = 33 + a by simp [sparseExponent]] at hw
  have hr : w * Nat.clog 2 ((k*w)*(k*w)) ≤
      W * (rowPower a).eval (Scales.mk d).P (Nat.clog 2 L + 1) := by
    apply le_trans (Nat.mul_le_mul (hw.trans (Nat.mul_le_mul_right _ hm))
      ((Nat.le_succ _).trans hx))
    simp only [rowPower,Monomial.eval,pow_one,pow_add]
    exact le_of_eq (by ac_rfl)
  have hlog : 2 ≤ Nat.clog 2 L + 1 :=
    (Frame.log_pos j).trans (Nat.succ_le_succ (Nat.clog_mono_right _ hl))
  have h1 := Monomial.plus_eval (Monomial.mk 0 0) (rowPower a) (Scales.mk d).P_pos hlog
  have h2 := Monomial.plus_eval ((Monomial.mk 0 0).plus (rowPower a)) (rowPower a)
    (Scales.mk d).P_pos hlog
  rw [Raised.ambient,Monomial.product_eval,← Nat.mul_assoc R.scale]
  apply le_trans _ (Nat.mul_le_mul_left W
    (Rules.root_log (p := p) (d := d) (N := j.measure) (le_refl L) (reserve a)))
  apply le_trans _ (Nat.mul_le_mul_left W ((Nat.add_le_add_right h1 _).trans h2))
  rw [Nat.mul_add,Nat.mul_add,show (Monomial.mk 0 0).eval (Scales.mk d).P
      (Nat.clog 2 L + 1) = 1 by simp [Monomial.eval],mul_one]
  exact Nat.add_le_add (Nat.add_le_add hz hr) hr

end GI.Faithful.Linked.Panel
