module

public import GIReduce.Bound.Ordinary.Linear.Dialogue

@[expose] public section

/-!
# A computable lower bound on the largest local logarithm

Only the order of the full kernel modulo the denominator is needed.
This avoids evaluating any of the abstract coordinate lifts when
testing whether a partly reduced top already fits the next stage.
-/

namespace GI.Faithful.Ordinary.Frame

open GI.Bound GI.Faithful.Layer

variable {d : ℕ} {j : Internal d} (F : Frame j) (hd : 5 ≤ d)

noncomputable def kernelLog := Nat.clog 2 (Nat.card F.project.range)

noncomputable def mean := F.kernelLog / F.m

theorem kernelLog_bound : F.kernelLog ≤ F.m * F.maxLog := by
  apply Nat.clog_le_of_le_pow
  rw [F.product_card,Nat.mul_comm,pow_mul]
  have hu : (∏ i, Nat.card (F.Part i)) ≤ ∏ _ : Fin F.m, 2 ^ F.maxLog := by
    apply Finset.prod_le_prod
    intro i _
    exact (Nat.le_pow_clog (by decide : 1 < 2) _).trans
      (Nat.pow_le_pow_right (by decide : 0 < 2) (F.local_le i))
  simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using hu

theorem mean_bound : F.mean ≤ F.maxLog :=
  Nat.div_le_of_le_mul F.kernelLog_bound

theorem kernelLog_mean : F.kernelLog ≤ F.m * (F.mean + 1) := by
  by_cases h : F.m = 0
  · rw [h,Nat.zero_mul]
    exact F.kernelLog_bound.trans (by rw [h,Nat.zero_mul])
  exact (Nat.lt_mul_div_succ _ (Nat.pos_of_ne_zero h)).le

theorem logOrder_bound : j.logOrder ≤ F.topLog + F.kernelLog := by
  apply Nat.clog_le_of_le_pow
  rw [F.order,← F.product_card,pow_add,Nat.mul_comm (2 ^ F.topLog)]
  exact Nat.mul_le_mul (Nat.le_pow_clog (by decide : 1 < 2) _)
    (Nat.le_pow_clog (by decide : 1 < 2) _)

theorem question_order : (F.question hd).pureTop.topLog ≤ j.logOrder := by
  apply Nat.clog_mono_right
  change Nat.card ((j.single hd).J.cover.group ⧸ (F.route hd).last.group) ≤
    Nat.card ((j.single hd).J.cover.group ⧸ (j.single hd).J.cover.denominator)
  rw [← Subgroup.index_eq_card,← Subgroup.index_eq_card]
  exact Nat.le_of_dvd (by rw [Subgroup.index_eq_card]; exact Nat.card_pos)
    (Subgroup.index_dvd_of_le (F.route hd).ascending)

def topCount := Nat.clog 2 ((F.goal hd).enlarge F.full).order

theorem topCount_eq : F.topCount hd = F.topLog := by
  rw [topCount,TopBase.order_eq]
  rfl

def meanCount := Nat.clog 2 ((Slice.start (j.single hd).J).width (F.goal hd)) / F.m

theorem meanCount_eq : F.meanCount hd = F.mean := by
  rw [meanCount,F.width]
  rfl

def upperCount := Nat.clog 2 (F.question hd).pureTop.J.order

theorem upperCount_eq : F.upperCount hd = (F.question hd).pureTop.topLog := by
  rw [upperCount,TopBase.order_eq]
  rfl

end GI.Faithful.Ordinary.Frame
