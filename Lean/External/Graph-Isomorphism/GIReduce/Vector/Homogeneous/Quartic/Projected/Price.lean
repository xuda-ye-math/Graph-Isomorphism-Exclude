module

public import GIReduce.Vector.Homogeneous.Quartic.Projected.Limits
public import GIReduce.Vector.Homogeneous.Quartic.Enlarged.Sixth

@[expose] public section

/-!
# Charging the projection and the ordinary table solver

The first matching width pays for a single plain table. Its local
reserve also covers preparing the joint image, selecting the independent
lifts and compressing the answer. Neither estimate uses answer validity.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame.Quartic.FullAttachment

open GI.Bound GI.Faithful.Linked

variable {d e k : ℕ} {j : Internal d} {R : Frame j} {t : Raised.Plan} {hd : 5 ≤ d}

private theorem right {T N : ℕ} (hp : 0 < T) (hn : 2 ≤ N) (a b : Monomial) :
    b.eval T N ≤ (a.plus b).eval T N :=
  (Nat.le_add_left _ _).trans (Monomial.plus_eval _ _ hp hn)

private theorem tableCost (hd : 5 ≤ d) (r : Tables.Rates) (p : Monomial)
    {n L : ℕ} (hL : 2 ≤ L) (hl : L ≤ p.eval (Scales.mk d).P j.measure)
    (hm : n ≤ (Matching.packet p).eval (Scales.mk d).P j.measure) :
    L^(64+r.operation) + (Ordinary.Table.price r).work.eval (Scales.mk d).F n ≤
      (Paired.work r p).eval (Scales.mk d).F j.measure ∧
    (Ordinary.Table.price r).calls.eval (Scales.mk d).P n ≤
      (Input.linkedCalls r p).eval (Scales.mk d).P j.measure := by
  have h₂ := (by decide : 2 ≤ 16).trans j.min_measure
  have hf := (Scales.mk d).F_pos
  have hp := (Scales.mk d).P_pos
  have hq := p.work_eval (sc := Scales.mk d) ((by decide : 2 ≤ 5).trans hd) j.measure
  have hw := hl.trans hq
  rw [Matching.packet_eval] at hm
  constructor
  · apply le_trans _ (right hf h₂ _ _)
    apply le_trans _ (right hf h₂ _ _)
    apply le_trans _ (right hf h₂ _ _)
    rw [Matching.work,Monomial.substitute_eval]
    apply le_trans _ (Monomial.plus_eval _ _ hf (hL.trans hw))
    apply Nat.add_le_add
    · rw [Monomial.eval,pow_zero,one_mul]
      exact (Nat.pow_le_pow_left hw _).trans
        (Nat.pow_le_pow_right ((by decide : 0 < 2).trans_le (hL.trans hw))
          (by unfold Matching.Problem.exponent; omega :
            64 + r.operation ≤ Matching.Problem.exponent r.operation))
    rw [Monomial.substitute_eval]
    apply Monomial.mono_size
    rw [Monomial.eval,pow_zero,one_mul]
    exact hm.trans (Nat.pow_le_pow_left hq 14)
  apply le_trans _ (right hp h₂ _ _)
  rw [Matching.calls,Monomial.substitute_eval]
  change _ ≤ ((Ordinary.Table.price r).calls.substitute ⟨0,14⟩).eval _ _
  rw [Monomial.substitute_eval]
  apply Monomial.mono_size
  rw [Monomial.eval,pow_zero,one_mul]
  exact hm

variable {q : Rules} (a : FullAttachment R t e) (S : Core t hd k)
    (budget : Bounds t e (lateTable t) q) (h : a.gate)

def projectedFee (t : Raised.Plan) (j : Internal d) := (vectorSize t j)^(64+t.rates.operation)

include S budget in
theorem projectedAllowance :
    projectedFee t j + (Ordinary.Table.price t.rates).work.eval (Scales.mk d).F
      ((a.projectedTable h).measure a.projectedTop) ≤ work t j / 6 ∧
    (Ordinary.Table.price t.rates).calls.eval (Scales.mk d).P
      ((a.projectedTable h).measure a.projectedTop) ≤ calls t j / 6 := by
  have h₂ := (by decide : 2 ≤ 16).trans
    (j.min_measure.trans (budget.paths.self_raised R).measure)
  have hL : 2 ≤ vectorSize t j := h₂.trans (Nat.le_self_pow (by decide : 39 ≠ 0) _)
  have hs := tableCost hd t.rates _ hL (table_width t.a (OrbitSolver.domain t) j)
    (a.projectedMeasure S budget.paths h)
  have fit := paired (budget.late j)
  exact ⟨hs.1.trans (fit.localWork.trans
    ((previous_work hd _ _).trans (half_stage_work hd budget.paths j))),
    hs.2.trans (fit.localCalls.trans (half_stage_calls budget.paths j))⟩

end GI.Faithful.Ordinary.Frame.Quartic.FullAttachment
