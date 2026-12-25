module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Controller
public import Isomorphism.First.Quartic.Ordinary.Comparisons.Call
public import Isomorphism.First.Quartic.Ordinary.Regular.Visible.Compiled
public import Isomorphism.First.Quartic.Ordinary.Residual.Credit

@[expose] public section

/-!
# Compiled exits for a row comparison

The copied presentation can be larger than the direct one. Its raised
scope still expresses the size as a fixed monomial in the original
measure and parameter. Taking the larger degree before specializing the
exit program gives one exponent for both copies and for both passes.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.OrdinaryRAM

open GI.Bound GI.RAM GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration GI.Quartic.Large.Linear

namespace Regular.Comparison.Call

variable {a : Site} (x : Call a)

theorem prepared_of_checked {m N : ℕ} {r : Exit.Engine}
    (h : Exit.Checked m N r a.j.measure a.hd x.G)
    (ok : ∀ z : a.R.Request a.t.rules, z.val.Good (a.f z)) : x.Prepared r m N where
  length := h.length
  test := h.test
  size hn := h.size _ (ok (x.request hn))
  finish hn := h.finish a.t.rates.operation _ (ok (x.request hn))

end Regular.Comparison.Call

namespace Invocation

open Regular.Comparison

def rowDegree (t : Raised.Plan) :=
  max (t.domain.param + t.domain.size)
    ((Raised.Late.domain t).param + (Raised.Late.domain t).size)

def rowExitPower (t : Raised.Plan) :=
  1 + (Stage.ticketMeasure t.a).param + rowDegree t * (Stage.ticketMeasure t.a).size

theorem rowExitPower_pos (t : Raised.Plan) : 0 < rowExitPower t := by
  unfold rowExitPower
  omega

variable {d e k N : ℕ} {hd : 5 ≤ d} {t : Raised.Plan} {U : Installation t e hd k}
    (a : Invocation U) (y : Mixed.Ticket a.R e) (hN : a.credit ≤ N)

include hN

theorem rowParent_bound (x : Regular.Comparison.Call (a.site y)) (hx : x.p.param + x.p.size ≤ rowDegree t) :
    x.u.measure ≤ N ^ rowDegree t := by
  have hu : x.u.measure ≤ N ^ (x.p.param + x.p.size) := by
    rw [Nat.pow_add]
    exact x.scope.measure.trans (x.p.monotone (a.param_bound hN) (a.measure_bound hN))
  exact hu.trans (Nat.pow_le_pow_right ((by decide : 0 < 2).trans_le (a.two hN)) hx)

theorem rowExit_bound (x : Regular.Comparison.Call (a.site y)) (hx : x.p.param + x.p.size ≤ rowDegree t) :
    x.v.measure ≤ N ^ rowExitPower t := by
  have hp := (by decide : 0 < 2).trans_le (a.two hN)
  apply le_trans (x.size.trans ((Stage.ticketMeasure t.a).monotone
    (a.param_bound hN) (a.rowParent_bound y hN x hx)))
  rw [Monomial.eval,← Nat.pow_mul,← Nat.pow_add]
  exact Nat.pow_le_pow_right hp (by unfold rowExitPower; omega)

theorem rowExit_prepared (x : Regular.Comparison.Call (a.site y)) (hx : x.p.param + x.p.size ≤ rowDegree t)
    (W : Engine.Traversal) (m : ℕ) :
    x.Prepared (Regular.Exit.engine W m (rowExitPower t)) m N := by
  have le : N ≤ N ^ rowExitPower t := Nat.le_self_pow (rowExitPower_pos t).ne' N
  exact x.prepared_of_checked (Regular.Exit.checked W m (rowExitPower t)
    a.j.measure hd x.G ((a.two hN).trans le) ((a.degree_bound hN).trans le)
    ((a.scale_bound hN).trans le) ((a.measure_bound hN).trans le)
    (a.rowExit_bound y hN x hx)) a.hf

end Invocation

end GI.Quartic.OrdinaryRAM
