module

public import Isomorphism.First.Quartic.First.Linear.Engine.Basic
public import Isomorphism.First.Quartic.Projection.After

@[expose] public section

/-!
# The startup scale is paid on every ordinary linear path

The fixed scan reserve already pays the full terminal capacity.
The proof covers an inconclusive terminal test, an immediate return
and every value of the later visit count.
-/

namespace GI.Quartic.Large.Linear.Engine.Startup

open GI.Faithful GI.Faithful.Ordinary GI.RAM

variable (x : Sample) (e : ℕ)

theorem scale_le : x.scale ≤ x.cap :=
  Nat.le_mul_of_pos_right _ (Nat.pow_pos ((by decide : 0 < 16).trans_le x.t.min_measure))

theorem reserve (n : ℕ) :
    x.cap ≤ SmallWork.full (x.cap^2) e n * x.t.perVisit := by
  have h : 0 < x.cap := (Scales.mk x.d).F_pos.trans_le (scale_le x)
  have hb : x.cap ≤ (x.cap^2)^8 :=
    (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans (Nat.le_self_pow (by decide) _)
  have hs := QuarticProjection.scan_lower e (h.trans_le hb)
  have hv : 0 < x.t.perVisit := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  exact hb.trans (hs.trans ((Nat.le_mul_of_pos_left _ (Nat.succ_pos n)).trans
    (Nat.le_mul_of_pos_right _ hv)))

theorem try_capacity : x.cap ≤ (x.j.tryLinear x.hd e).2 := by
  refine le_trans ?_ (Nat.le_add_left _ _)
  change x.cap ≤ (x.t.runLinear x.t.measure e).2
  unfold TopQuestion.runLinear
  split <;> exact reserve x e _

theorem actual_capacity (F : Frame x.j) (visits : ℕ) :
    x.cap ≤ F.actualFee x.hd e visits :=
  (reserve x e _).trans (Nat.le_add_left _ _)

theorem try_le : x.scale ≤ (x.j.tryLinear x.hd e).2 :=
  (scale_le x).trans (try_capacity x e)

theorem actual_le (F : Frame x.j) (visits : ℕ) :
    x.scale ≤ F.actualFee x.hd e visits :=
  (scale_le x).trans (actual_capacity x e F visits)

end GI.Quartic.Large.Linear.Engine.Startup
