module

public import GIReduce.Bound.LogSquared.Joined.Expanded

@[expose] public section

/-!
# Separate allowances for late work and requests

The number of trials is only quadratic in the sum of the two
displayed degrees. The return cost appears only in the work bound.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Joined
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Faithful.Linked
open GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Mixed
open Focused Track
variable {d w u N e a t work calls : ℕ} {j v : Internal d} {c : Rules}
    {R : Frame j} {F : Frame v} {G Q : Type} [Group G] [Group Q]

open GI.Tables.Size

theorem rounds (main : GI.CFSG) (y : Track.Ticket R e) (entry : y.frame.Entry F) :
    Iteration.count F.degree (F.markCount true) ≤ Early.degree j e := by
  obtain ⟨hd,hf⟩ := domains main y entry
  have h := (ample j e).1
  apply (Iteration.count_power h hd hf).trans
  rw [Early.degree,Rows.lengthPower,Nat.mul_assoc Marks.exponent,pow_mul]
  exact Nat.pow_le_pow_right ((by decide : 0 < 16).trans_le h) (by decide)

variable {rounds fee exit : ℕ}

theorem charge (h : 2 ≤ N) (hd : Early.degree j e ≤ N) (hr : rounds ≤ N)
    (hf : fee ≤ N) (hw : work ≤ N) (he : exit ≤ N) :
    RowSource.joinedWork rounds (effort j e fee work) exit fee ≤ N^16 := by
  have hf' := one hf
  have hc := Early.effort h hd hf hw
  exact plus h (mul (one hr) (plus h hc hf'))
    (plus h hf' (plus h hc (plus h (plus h (one he) hf') hf')))

theorem requests (h : 2 ≤ N) (hd : Early.degree j e ≤ N) (hr : rounds ≤ N)
    (hc : calls ≤ N) :
    RowSource.joinedCalls rounds (count j e calls) ≤ N^10 := by
  have hc' := Early.count h hd hc
  exact plus h (mul (one hr) hc') (plus h hc' (one ((by decide : 1 ≤ 2).trans h)))

end GI.LogSquared.Wide.Joined
end
