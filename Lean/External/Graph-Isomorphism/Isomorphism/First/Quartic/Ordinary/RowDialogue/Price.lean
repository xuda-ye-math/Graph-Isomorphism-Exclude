module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Controller
public import Isomorphism.First.Quartic.Ordinary.RowDialogue.Uniform
public import Isomorphism.First.Quartic.Ordinary.Comparisons.Routes
public import Isomorphism.First.Quartic.Ordinary.ActiveCharges.Bound

@[expose] public section

/-!
# Pricing actual roots and responses of an invoked comparison

The active trace bounds a reached row request without assuming that
its list was compressed. For a restoration reply the child correctness
theorem provides the quadratic generator bound. Its serialized length
is polynomial in the common raised exit bound, including copied exits.
-/

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

open scoped GI.Quartic.OrdinaryRAM.Timing

noncomputable section

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.OrdinaryRAM

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration
open Regular Regular.Comparison

namespace Regular.Comparison

theorem Call.good {a : Site} (x : Call a)
    (hf : ∀ z : a.R.Request a.t.rules, z.val.Good (a.f z)) :
    x.v.Good (x.branch.body.run a.f) := by
  apply x.branch.valid a.f True.intro (fun z _ => hf z)
  intro child _ valid
  exact a.P.correct _ a.f (program_correct a.S a.h a.T a.L) valid

theorem power_poly (p : ℕ) : Poly (fun N => N^p) := by
  refine ⟨1,p,fun N => ?_⟩
  rw [one_mul]
  exact Nat.pow_le_pow_left (Nat.le_succ N) p

def costs (t : Raised.Plan) (layer start : Routine) (ex : Exit.Engine) (m : ℕ) : Costs where
  start := start
  exit := ex.routine m
  root N := (3+layer.A) * N^(1+(t.domain.param+t.domain.size)*3950+layer.b)
  reply N := (N^Invocation.rowExitPower t + 2)^5
  root_poly := (Poly.const _).mul (power_poly _)
  reply_poly := (power_poly 5).comp ((power_poly _).add (Poly.const 2))

end Regular.Comparison

namespace Invocation

variable {d e k N m : ℕ} {hd : 5 ≤ d} {t : Raised.Plan} {U : Installation t e hd k}
    (a : Invocation U) (y : Mixed.Ticket a.R e) (hN : a.credit ≤ N)
    (layer start : Routine) (ex : Exit.Engine)
include hN

theorem rowCapacity : Capacity d N :=
  ⟨a.two hN,a.degree_bound hN,a.scale_bound hN,a.work_bound hN⟩

theorem rowResponse (m : ℕ) (x : Regular.Comparison.Call (a.site y))
    (hx : x.p.param + x.p.size ≤ rowDegree t) :
    (x.word.reply (x.branch.body.run a.f)).length ≤ (costs t layer start ex m).reply N := by
  have hl := x.v.degree_le_measure.trans (a.rowExit_bound y hN x hx)
  exact (x.v.reply_size _ (x.good a.hf)).trans
    (Nat.pow_le_pow_left (Nat.add_le_add_right hl 2) 5)

theorem rowRoot {c : Controller} (hc : c.layers = layer)
    (hr : (a.site y).VisibleLayers m visibleFormat c N)
    (q : (a.site y).Job) (hq : q ∈ (a.site y).path) :
    (visibleFormat.visibleWord a.j.measure q).input.length ≤ (costs t layer start ex m).root N := by
  subst layer
  have hv := Site.visible_payload_length hr (ActiveCharges.start (a.site y))
    (ActiveCharges.replies (a.site y) a.hf) q hq
  exact hv.trans (ActiveCharges.price (a := a.site y) c (a.measure_bound hN) (a.ticket_bound y hN))

end Invocation
end GI.Quartic.OrdinaryRAM

