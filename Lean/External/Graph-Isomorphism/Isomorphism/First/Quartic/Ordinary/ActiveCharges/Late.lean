module

public import Isomorphism.First.Quartic.Ordinary.ActiveCharges.Replies
public import Isomorphism.First.Quartic.Ordinary.Regular.Visible.Packets

@[expose] public section

/-!
# Uniform reply bound in a late frame

Only the row case needs the actual list bound in addition to its
semantic predicate. The other three cases include a generator
bound as part of their respective notions of correctness.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.ActiveCharges

open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame GI.Tasks


variable {d k : ℕ} {j : Internal d} {hd : 5 ≤ d} {F : Frame j} {he : F.Exact}

def lateShort : (q : F.LateJob he hd k) → q.Reply → Prop
  | .layer (.rows _), z => Tables.Compact (j.degree+j.degree) z
  | .layer .upper, _ => True
  | .layer (.paired _ _), _ => True
  | .affine _, _ => True

theorem pairSize (j : Internal d) : (2*j.degree+2)^5 ≤ j.measure^10 := by
  have h : 2*j.degree+2 ≤ j.measure^2 := by
    have ht := j.header.1
    have hs := Nat.mul_le_mul_left j.measure j.min_measure
    rw [pow_two]
    omega
  exact (Nat.pow_le_pow_left h 5).trans_eq (pow_mul _ 2 5).symm

set_option exponentiation.threshold 1024

theorem late (m : ℕ) (q : F.LateJob he hd k) (z : q.Reply)
    (good : q.Good z) (short : lateShort q z) :
    ((visibleFormat.visibleLate m q).reply z).length ≤ j.measure^395 := by
  have hm := (show 1 ≤ 16 by decide).trans j.min_measure
  cases q with
  | affine y => exact affine m y z good
  | layer q =>
    let s := F.lateStage he
    have hu := (pairSize j).trans (Nat.pow_le_pow_right hm (by decide : 10 ≤ 395))
    cases q with
    | upper =>
      exact (s.upper.reply_size z good).trans
        ((Nat.pow_le_pow_left (by omega : j.degree+2 ≤ 2*j.degree+2) 5).trans hu)
    | paired w y =>
      have h := (s.secondRequest w y).reply_size z good
      change _ ≤ (j.degree+j.degree+2)^5 at h
      rw [← two_mul] at h
      exact h.trans hu
    | rows w =>
      exact (rows s w z short).trans (Nat.pow_le_pow_right hm (by decide : 5 ≤ 395))

end GI.Quartic.OrdinaryRAM.Regular.ActiveCharges
