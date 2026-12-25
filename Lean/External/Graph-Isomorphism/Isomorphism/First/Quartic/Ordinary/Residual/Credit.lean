module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Model
public import GIReduce.Bound.Enumeration.Ordinary.Controller
public import GITheory.Bound.Enumeration.Scale
public import GIReduce.Bound.Height.Initial.Scale
public import Isomorphism.First.Quartic.Ordinary.Residual.Sources
public import Isomorphism.First.Quartic.Ordinary.Residual.Visible
public import Isomorphism.First.Quartic.Ordinary.Regular.Target
public import Isomorphism.First.Quartic.Ordinary.Exit.Top

@[expose] public section

/-!
# Uniform bounds for the descendants of a prepaid invocation

All descendants share the original measure and the degree. Their
own presentation sizes are bounded directly on the mixed path.
Only the visit count, never a chain of substituted polynomials,
multiplies the local mathematical work.
-/

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

open scoped GI.Quartic.OrdinaryRAM.Timing

noncomputable section

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.OrdinaryRAM.Invocation

open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration (program_priced)
open GI.Quartic.Large.Linear

set_option exponentiation.threshold 1024

variable {d e k N : ℕ} {hd : 5 ≤ d} {t : Raised.Plan} {U : Installation t e hd k}
    (a : Invocation U)

/-- This physical bound depends on the input, even when a simulated local
algorithm has a larger structural allowance in the mixed dialogue. -/
abbrev credit := 2 + d + a.j.measure + max (Scales.mk d).P (Timing.work d)

def exitPower (t : Raised.Plan) :=
  1 + (Stage.ticketMeasure t.a).param +
    (t.domain.param+t.domain.size)*(Stage.ticketMeasure t.a).size

variable (hN : a.credit ≤ N)

include hN

theorem limit_bound : 2 + d + a.j.measure ≤ N := (Nat.le_add_right _ _).trans hN

theorem degree_bound : d ≤ N := by
  have h := a.limit_bound hN
  omega

theorem measure_bound : a.j.measure ≤ N := (Nat.le_add_left _ _).trans (a.limit_bound hN)

theorem min_bound : 16 ≤ N := a.j.min_measure.trans (a.measure_bound hN)

theorem two : 2 ≤ N := (by decide : 2 ≤ 16).trans (a.min_bound hN)

theorem work_bound : Timing.work d ≤ N :=
  (le_max_right _ _).trans ((Nat.le_add_left _ _).trans hN)

theorem scale_bound : (Scales.mk d).W ≤ N := (Timing.lower hd).trans (a.work_bound hN)

theorem param_bound : (Scales.mk d).P ≤ N :=
  (le_max_left _ _).trans ((Nat.le_add_left _ _).trans hN)

omit hN in
theorem ticket_bound (y : Mixed.Ticket a.R e) (hN : a.credit ≤ N) :
    y.job.measure ≤ N ^ (t.domain.param+t.domain.size) := by
  rw [Nat.pow_add]
  exact (U.S.scope U.h.paths y).measure.trans
    (t.domain.monotone (a.param_bound hN) (a.measure_bound hN))

omit hN in
theorem exit_bound (y : Mixed.Ticket a.R e) (x : Regular.Exit.Target (a.site y))
    (hN : a.credit ≤ N) :
    x.v.measure ≤ N ^ exitPower t := by
  have hp : 0 < N := (by decide : 0 < 2).trans_le (a.two hN)
  apply le_trans (x.size.trans ((Stage.ticketMeasure t.a).monotone
    (a.param_bound hN) (a.ticket_bound y hN)))
  rw [Monomial.eval,← Nat.pow_mul,← Nat.pow_add]
  exact Nat.pow_le_pow_right hp (by unfold exitPower; omega)

omit hN in
theorem packet_bound (y : Mixed.Ticket a.R e) (hN : a.credit ≤ N) :
    (regularVisible a.R y).length ≤ N ^ (1 + (t.domain.param+t.domain.size)*8 + 1) := by
  let z := (t.domain.param+t.domain.size)*8
  have hx : (visiblePacket y.frame).length ≤ N ^ z := by
    unfold z
    rw [Nat.pow_mul]
    exact (Large.visible_bound y.frame).trans (Nat.pow_le_pow_left (a.ticket_bound y hN) _)
  have hm := a.measure_bound hN
  have hn := a.min_bound hN
  have ha := Nat.le_self_pow (by omega : 1+z ≠ 0) N
  have hb := Nat.pow_le_pow_right (by omega : 0 < N) (by omega : z ≤ 1+z)
  have hu := Nat.mul_le_mul_left (N^(1+z)) (by omega : 3 ≤ N)
  change (Codec.nat.put a.j.measure ++ visiblePacket y.frame).length ≤ N ^ (1+z+1)
  rw [List.length_append,Codec.nat_length,Nat.pow_succ]
  omega

omit hN in
theorem path_bound (y : Mixed.Ticket a.R e) (hN : a.credit ≤ N) :
    (a.site y).path.length ≤ N ^ ((t.domain.param+t.domain.size)*4) := by
  rw [Nat.pow_mul]
  exact (y.frame.layers_length y.exact hd U.S.affine U.S.bounded (a.site y).fee
    (a.site y).answer).trans ((Router.length y.frame).trans
      (Nat.pow_le_pow_left (a.ticket_bound y hN) _))

omit hN in
theorem node_cost (x : (Jobs.family a.R t e hd k).Node)
    (hx : Reach a.P a.f a.root x) (hN : a.credit ≤ N) (hw : GI.Enumeration.workScale d ≤ N) :
    (a.P.execute x).localCost a.f ≤
      N ^ (GI.Bound.HeightScale.visitExponent + (t.rules.prices.work.param + t.rules.prices.work.size)) := by
  have h := a.P.localCost x a.f (program_priced U.S U.h (GI.Faithful.Ordinary.Frame.Enumeration.Core.top U.S) a.L)
  rw [Nat.pow_add, Nat.pow_add N t.rules.prices.work.param]
  exact h.trans (Nat.mul_le_mul
    ((a.count x hx).trans (Nat.pow_le_pow_left (a.measure_bound hN) _))
    (t.rules.prices.work.monotone hw (a.measure_bound hN)))

end GI.Quartic.OrdinaryRAM.Invocation
