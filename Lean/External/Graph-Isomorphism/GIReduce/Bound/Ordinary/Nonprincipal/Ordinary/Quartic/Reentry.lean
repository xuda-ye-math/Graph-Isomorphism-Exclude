module

public import GITheory.FPT.Classification
public import GITheory.FPT.Local
public import GIReduce.Bound.Ordinary.Enlarge.Solver.Mixed.Controller

@[expose] public section

/-!
# Routing a compressed ordinary return

A zero-mass return is decided by the terminal top test. A failed test
certifies positive mass and is the only way to enter the recursive port.
One third of the plan suffices even after reserving a second return
charge for the local conversion.
-/

namespace GI.Faithful.Ordinary.Frame.Mixed

noncomputable section

open GI.Bound GI.Tasks GI.Height GI.Faithful.Ordinary

universe i

variable {d k : ℕ} {j u : Internal d} {R : Frame j} {T : Raised.Plan}
    {X : Tariff.Auxiliary.{i}} {node : Ticket R k ⊕ X.Job} {y : State}
    (go : Respond R T k X node)
    (models : GI.CFSG.Factors) (est : OuterBudget.EstimatesAt GI.CFSG.Scale.floor)
    (price : Budget T k) (hd : 5 ≤ d)
    (reach : Reached R k y) (hl : (family R k X).label node = y.label)
    (F : Frame u) (he : F.Exact) (hc : u.Compact)
    (edge : Edge d (factor d k) y (ordinary F))

theorem ownTicket (u : Internal d) (a : ℕ) :
    u.measure ≤ (Stage.ticketMeasure a).eval (Scales.mk d).P u.measure := by
  rw [Stage.ticketMeasure,Monomial.substitute_eval,Monomial.eval,pow_zero,one_mul]
  exact (Stage.measure_le a).trans (Nat.le_self_pow (by decide) _)

include hd in
theorem reentry_budget (hs : R.Raised F T.domain T.depth) :
    let fee := (returnPrice T.rates.operation).eval (Scales.mk d).F u.measure
    fee + fee ≤ T.totalWork.eval (Scales.mk d).F j.measure / 3 ∧
      1 ≤ T.totalCalls.eval (Scales.mk d).P j.measure / 3 := by
  have hx := Raised.expense (r := T.rates) hd (ownTicket u T.a)
  constructor
  · rw [Nat.le_div_iff_mul_le (by decide),Nat.mul_comm]
    refine le_trans ?_ (T.work F j hd hs.measure)
    refine le_trans ?_ (Nat.le_add_left _ _)
    apply Nat.mul_le_mul (by omega)
    unfold Raised.oneWork
    omega
  rw [Nat.le_div_iff_mul_le (by decide),Nat.mul_comm]
  apply le_trans _ (T.calls F j hs.measure)
  apply Nat.mul_le_mul (by omega)
  unfold Raised.oneCalls
  omega

def reentry : Branch.Fragment go u.Reply u.Good True F.taskMass 0
    (T.totalWork.eval (Scales.mk d).F j.measure / 3)
    (T.totalCalls.eval (Scales.mk d).P j.measure / 3) :=
  let scope : R.Raised F T.domain T.depth :=
    Reached.raised models est price (.extend reach edge) (.inr hc)
  let piece := Raised.route go scope (T.grant j) F hd le_rfl (ownTicket u T.a)
    (fun hn => resumePort node reach hl F he (F.unfinished_mass hd hn) hc edge)
  let hb := reentry_budget (T := T) hd F scope
  (piece.charge ((returnPrice T.rates.operation).eval (Scales.mk d).F u.measure)).price hb.1 hb.2

end

end GI.Faithful.Ordinary.Frame.Mixed
