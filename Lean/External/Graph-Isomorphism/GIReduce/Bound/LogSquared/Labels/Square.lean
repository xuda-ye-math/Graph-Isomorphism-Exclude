module

public import GIReduce.Bound.LogSquared.Labels.Margin
public import GIReduce.Bound.LogSquared.Wide.Bounds

@[expose] public section

/-!
# The label list fits in one extra copy of the input allowance

The square comes from sifting the auxiliary group. In particular
no bound on its original generator list is assumed here.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Labels
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tables
open GI.Faithful.Ordinary.Table.Local
variable {d w u N t s : ℕ} {j : Internal d} {c : Rules} {F : Frame j}
    {G : Type} [Group G] {R : Numbered d s G} (S : Split R)

private theorem growth {m : ℕ} (hm : 16 ≤ m) (hw : 4 ≤ w) :
    (w+2)^2 * m^4 ≤ m^(w+2) := by
  induction w,hw using Nat.le_induction with
  | base =>
    rw [show 4+2 = 2+4 by decide,pow_add]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
  | succ w _ ih =>
    rw [Nat.succ_add,pow_succ m (w+2)]
    have hs := Nat.pow_le_pow_left (by omega : w+2+1 ≤ (w+2)*2) 2
    rw [mul_pow] at hs
    exact (Nat.mul_le_mul_right (m^4) hs).trans
      ((Nat.mul_right_comm ((w+2)^2) (2^2) (m^4)).le.trans
        (Nat.mul_le_mul ih (by omega)))

theorem square (j : Internal d) (hw : 4 ≤ w) :
    allowance d (Origin.size j w w)^2 ≤ Origin.size j w w := by
  let m := (d+2)*j.measure
  have h := j.min_measure
  have hm : 16 ≤ m := h.trans (Nat.le_mul_of_pos_left _ (by omega))
  have hd : 6*d ≤ m := by
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul (by omega : d ≤ d+2) (by omega)
  have hl : Nat.clog 2 (m^(w+2)) ≤ m*(w+2) := by
    apply Nat.clog_le_of_le_pow
    rw [pow_mul]
    exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
  rw [Origin.size,← mul_pow,allowance]
  apply (Nat.pow_le_pow_left (Nat.mul_le_mul hd hl) 2).trans
  rw [show (m*(m*(w+2)))^2 = (w+2)^2*m^4 by ring]
  exact growth hm hw

end GI.LogSquared.Wide.Labels
end
