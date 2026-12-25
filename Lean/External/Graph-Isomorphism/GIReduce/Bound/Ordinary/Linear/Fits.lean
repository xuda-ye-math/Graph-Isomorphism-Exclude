module

public import GIReduce.Bound.Ordinary.Linear.Mean

@[expose] public section

/-!
# Admitting partly reduced kernels

Even when a large nonsolvable section remains, it can be passed to
the next stage if the remaining order is small enough. The second
invocation must meet the small-index test as well.
-/

namespace GI.Faithful.Ordinary.Frame

open GI.Bound

variable {d : ℕ} {j : Internal d} (F : Frame j) (hd : 5 ≤ d) (c : Rules)

def Fits : Prop :=
  (F.question hd).pureTop.topLog ≤ (F.topLog + F.mean + 1) *
    c.ambient.eval (Scales.mk d).P (Nat.clog 2 j.measure + 1) ∧
  (F.topLog = 0 → (F.question hd).pureTop.topLog ≤ (d+2+Nat.clog 2 j.measure)^c.index)

instance fitsTest : Decidable (F.Fits hd c) :=
  decidable_of_iff
    (F.upperCount hd ≤ (F.topCount hd + F.meanCount hd + 1) *
      c.ambient.eval (Scales.mk d).P (Nat.clog 2 j.measure + 1) ∧
     (F.topCount hd = 0 → F.upperCount hd ≤ (d+2+Nat.clog 2 j.measure)^c.index))
    (by rw [F.topCount_eq,F.meanCount_eq,F.upperCount_eq]; rfl)

theorem fits_allowed (h : F.Fits hd c)
    (hb : packetPrice.eval (Scales.mk d).P j.measure ≤ c.prices.bits.eval (Scales.mk d).P j.measure) :
    F.Allowed c (F.question hd).pureTop := by
  refine ⟨(F.question_bits hd).trans hb, h.1.trans ?_, ?_,?_⟩
  · exact Nat.mul_le_mul_right _ (Nat.add_le_add_right
      (Nat.add_le_add_left F.mean_bound _) _)
  · exact Nat.mul_pos (Nat.succ_pos _)
      (c.base.pos (Scales.mk d).P_pos (Nat.succ_pos _))
  · rw [F.index_eq hd]
    exact h.2

theorem fits_of_reached (h : F.Reached hd) : F.Fits hd c := by
  unfold Fits
  rw [F.top_eq hd h]
  constructor
  · apply (Nat.le_mul_of_pos_right _
      (c.ambient.pos (Scales.mk d).P_pos (Nat.succ_pos (Nat.clog 2 j.measure)))).trans'
    exact (Nat.le_add_right _ _).trans (Nat.le_succ _)
  · intro he
    rw [he]
    exact Nat.zero_le _

theorem upper_small_count
    (h : F.m ≤ c.ambient.eval (Scales.mk d).P (Nat.clog 2 j.measure + 1)) :
    (F.question hd).pureTop.topLog ≤ (F.topLog + F.mean + 1) *
      c.ambient.eval (Scales.mk d).P (Nat.clog 2 j.measure + 1) := by
  rw [Nat.add_assoc,Nat.add_mul]
  apply (F.question_order hd).trans
  apply F.logOrder_bound.trans
  refine Nat.add_le_add (Nat.le_mul_of_pos_right _
    (c.ambient.pos (Scales.mk d).P_pos (Nat.succ_pos _))) ?_
  rw [Nat.mul_comm (F.mean + 1)]
  exact F.kernelLog_mean.trans (Nat.mul_le_mul_right _ h)

theorem fits_of_few (ht : F.topLog ≠ 0)
    (h : F.m ≤ c.ambient.eval (Scales.mk d).P (Nat.clog 2 j.measure + 1)) :
    F.Fits hd c := ⟨F.upper_small_count hd c h,fun hz => False.elim (ht hz)⟩

theorem fits_of_small_index
    (h : F.m ≤ c.ambient.eval (Scales.mk d).P (Nat.clog 2 j.measure + 1))
    (hi : (F.question hd).pureTop.topLog ≤ (d+2+Nat.clog 2 j.measure)^c.index) :
    F.Fits hd c := ⟨F.upper_small_count hd c h,fun _ => hi⟩

end GI.Faithful.Ordinary.Frame
