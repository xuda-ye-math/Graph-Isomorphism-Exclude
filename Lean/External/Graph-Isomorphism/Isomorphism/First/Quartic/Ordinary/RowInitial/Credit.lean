module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Controller
public import Isomorphism.First.Quartic.Ordinary.RowInitial.Price
public import Isomorphism.First.Quartic.Ordinary.Comparisons.EarlyProof

@[expose] public section

/-!
# The root credit pays every reached first comparison

The bound is uniform in the degree, the frame and the current ticket.
The first-stage call estimate counts the actual comparisons, including
those with an empty result. The root packet bound is taken from the
layer program before any comparison routine is selected.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.OrdinaryRAM.Invocation

open GI.RAM GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration
open Regular Regular.Comparison Regular.Comparison.Initial

private theorem atSite (s : Site) (w : GeneratorCoset (s.y.job.cover.group × s.y.job.cover.group)) :
    (Early.plan s w).external.length ≤
      (Raised.comparisonCalls s.t.a s.t.domain s.t.rates).eval (Scales.mk s.d).P s.j.measure := by
  dsimp only [Early.plan]
  exact (Early.initial s w).calls s.f

variable {d e k N m : ℕ} {hd : 5 ≤ d} {t : Raised.Plan} {U : Installation t e hd k}
    (a : Invocation U) (y : Mixed.Ticket a.R e) (hN : a.credit ≤ N)
include hN

theorem comparisonReply (q : RowFocus.Question (a.site y)) :
    (RowFocus.answer (a.site y) q).length ≤ response t N :=
  Large.Whole.reply_size q.val (a.f q) (a.hf q)
    (q.property.bits.trans (power_le t.rules.prices.bits a.j
      (a.param_bound hN) (a.measure_bound hN)))

theorem comparisonInput {c : Controller}
    (hr : (a.site y).VisibleLayers m visibleFormat c N)
    (q : (a.site y).Job) (hq : q ∈ (a.site y).path) :
    (visibleFormat.visibleWord a.j.measure q).input.length ≤ incoming t c.layers N := by
  have hv := Site.visible_payload_length hr (ActiveCharges.start (a.site y))
    (ActiveCharges.replies (a.site y) a.hf) q hq
  exact hv.trans (ActiveCharges.price (a := a.site y) c (a.measure_bound hN) (a.ticket_bound y hN))

theorem comparisonCount (w : GeneratorCoset (y.job.cover.group × y.job.cover.group)) :
    (Early.plan (a.site y) w).external.length ≤ calls t N := by
  apply le_trans _ (power_le (Raised.comparisonCalls t.a t.domain t.rates) a.j
    (a.param_bound hN) (a.measure_bound hN))
  exact atSite (a.site y) w

theorem comparisonPrice {c : Controller}
    (hr : (a.site y).VisibleLayers m visibleFormat c N)
    (w : GeneratorCoset (y.job.cover.group × y.job.cover.group))
    (hw : Remaining.rows w ∈ (a.site y).path) :
    (Initial.source (Early.plan (a.site y) w)).wideSize +
      space (c.layers.fee N) (Early.plan (a.site y) w).root.length ≤ price t c.layers N := by
  apply pay (Early.plan (a.site y) w) (a.degree_bound hN) (a.scale_bound hN)
    (a.work_bound hN) (a.comparisonInput y hN hr _ hw)
  · exact a.comparisonCount y hN w
  exact fun q _ => a.comparisonReply y hN q

end GI.Quartic.OrdinaryRAM.Invocation

