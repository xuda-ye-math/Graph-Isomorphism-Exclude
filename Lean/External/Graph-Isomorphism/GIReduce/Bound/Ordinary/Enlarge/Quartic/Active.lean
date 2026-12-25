module

public import GIReduce.Bound.Ordinary.Enlarge.Quartic.Controller

@[expose] public section

/-!
# Allowances for the three preliminary stages

The reserve for a single request already fits one third of a node's
allowance. The domain bound contains the original measure, so its
fourth power covers the three stages without increasing the tariff.
-/

namespace GI.Faithful.Ordinary.Frame.Quartic

open GI.Bound

variable {d k e : ℕ} {hd : 5 ≤ d} {t : Raised.Plan}

structure Active (t : Raised.Plan) (e : ℕ) (hd : 5 ≤ d) (k : ℕ) where
  atRoot : ∀ {j : Internal d} (R : Frame j), R.Exact → 0 < R.taskMass → Addresses R t e hd k

/-- When there are no auxiliary subproblems beyond the original
two summands, use the ordinary linear and orbit actions directly. -/
noncomputable def Active.original
    (linear : ∀ {j : Internal d} (R : Frame j), R.Exact → 0 < R.taskMass →
      ∀ z : (Elementary.LinearSolver.jobs R t e hd k).Job, LinearAction (t := t) z)
    (orbit : ∀ {j : Internal d} (R : Frame j), R.Exact → 0 < R.taskMass →
      ∀ z : (OrbitSolver.jobs R t e hd k).Job, OrbitAction (t := t) z) :
    Active t e hd k where
  atRoot R he hm := {
    X := jobs R t e hd k
    linear := Tariff.Auxiliary.inl _ _
    orbit := Tariff.Auxiliary.inr _ _
    run := auxiliary (linear R he hm) (orbit R he hm) }

private theorem allowance {T N : ℕ} {p : Monomial} (h : 2 ≤ p.eval T N) :
    3 ≤ ((Monomial.mk 0 4).substitute p).eval T N := by
  rw [Monomial.substitute_eval,Monomial.eval,pow_zero,one_mul]
  exact (by decide : 3 ≤ 2^4).trans (Nat.pow_le_pow_left h _)

private theorem size (h : Mixed.Budget t e) (j : Internal d) :
    2 ≤ t.domain.eval (Scales.mk d).P j.measure :=
  ((by decide : 2 ≤ 16).trans j.min_measure).trans
    ((Mixed.packet_original d _ e).trans (h.domain d _))

theorem stage_work (hd : 5 ≤ d) (h : Mixed.Budget t e) (j : Internal d) :
    localWork t.other j ≤ work t j / 3 := by
  have hf := GI.Quartic.work_pos d
  have h2 := (by decide : 2 ≤ 16).trans j.min_measure
  have hm := (size h j).trans
    (t.domain.work_eval (sc := Scales.mk d) ((by decide : 2 ≤ 5).trans hd) _)
  have hq := hm.trans (GI.Quartic.old_eval_le hd _ _)
  rw [Nat.le_div_iff_mul_le (by decide : 0 < 3),Nat.mul_comm]
  apply le_trans _ (Monomial.plus_eval _ _ hf h2)
  apply le_trans _ (Nat.le_add_left _ _)
  rw [Monomial.product_eval]
  exact Nat.mul_le_mul (allowance hq)
    ((Nat.le_add_right _ _).trans (Monomial.plus_eval _ _ hf h2))

theorem stage_calls (h : Mixed.Budget t e) (j : Internal d) :
    localCalls t.other j ≤ calls t j / 3 := by
  rw [Nat.le_div_iff_mul_le (by decide : 0 < 3),Nat.mul_comm]
  change _ ≤ t.totalCalls.eval (Scales.mk d).P j.measure
  rw [Raised.Plan.totalCalls,Monomial.product_eval]
  exact Nat.mul_le_mul (allowance (size h j))
    ((Nat.le_add_right _ _).trans (Monomial.plus_eval _ _ (Scales.mk d).P_pos
      ((by decide : 2 ≤ 16).trans j.min_measure)))

end GI.Faithful.Ordinary.Frame.Quartic
