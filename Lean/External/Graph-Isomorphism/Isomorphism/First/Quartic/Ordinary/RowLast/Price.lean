module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Controller
public import GITheory.Bound.Enumeration.Scale
public import Isomorphism.First.Quartic.Ordinary.RowLast.Count

@[expose] public section

/-!
# A polynomial allowance for the local queries of a late initializer

The replay tape records only replies preceding the ordinary call.
Their number is bounded by the call allowance of the full comparison,
and each uses the common input-size limit of the ambient installation.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.OrdinaryRAM.Regular.Comparison.Last

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration GI.Faithful.Linked
open GI.Quartic.Large.Replay (record)
open RowFocus GI.Tasks

variable {t : Raised.Plan}
open Initial

def queryCount (t : Raised.Plan) := Initial.power (lateTable t).prices.calls

def price (t : Raised.Plan) (layer : Routine) (N : ℕ) :=
  2+N+N+N+incoming t layer N+queryCount t N+queryCount t N*(2*response t N+1) +
    space (layer.fee N) (incoming t layer N)

theorem price_poly (t : Raised.Plan) (layer : Routine) : Poly (price t layer) := by
  have r := incoming_poly t layer
  have c : Poly (queryCount t) := power_poly' _
  have b := ((Poly.const 2).add Poly.input).add Poly.input
  have z := ((b.add Poly.input).add r).add c
  have tape := c.mul (((Poly.const 2).mul (response_poly t)).add (Poly.const 1))
  exact (z.add tape).add ((((Poly.const 2).mul r).add (Poly.const 2)).add (routine_poly layer))

namespace Visit

variable (v : Visit t)

theorem count {N : ℕ} (hN : v.a.credit ≤ N) :
    v.issues.length ≤ queryCount t N :=
  v.local_count.trans (Initial.power_le (lateTable t).prices.calls
    v.a.j (v.a.param_bound hN) (v.a.measure_bound hN))

theorem estimate {α : Type*} {layer : Routine} {N : ℕ}
    (s : Layers.Source) (qs : List α) (ask reply : α → Bits)
    (log : qs.map (fun q => (ask q,reply q)) = s.log)
    (hd : s.d ≤ N) (hs : (Scales.mk s.d).W ≤ N) (hw : Timing.work s.d ≤ N)
    (hr : s.v.length ≤ incoming t layer N) (hl : qs.length ≤ queryCount t N)
    (hy : ∀ q ∈ qs, (reply q).length ≤ response t N) :
    s.wideSize + space (layer.fee N) s.v.length ≤ price t layer N := by
  have ht := Initial.tape_length qs ask reply _ hy
  have base := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left hd 2) hs) hw
  have before := Nat.add_le_add (Nat.add_le_add base hr) hl
  rw [Layers.Source.wideSize,← log,List.length_map]
  exact Nat.add_le_add (Nat.add_le_add before (ht.trans (Nat.mul_le_mul_right _ hl)))
    (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ hr) _) _)

theorem price_bound {layer : Routine} {N : ℕ} (hN : v.a.credit ≤ N)
    (hr : v.plan.root.length ≤ incoming t layer N) :
    v.recorded.wideSize + space (layer.fee N) v.recorded.v.length ≤ price t layer N :=
  estimate (t := t) (layer := layer) v.recorded v.issues v.site.visible.question
    (RowFocus.answer v.site) v.recorded_eq (v.a.degree_bound hN) (v.a.scale_bound hN)
    (v.a.work_bound hN) hr (v.count hN) (fun q _ => v.a.comparisonReply v.y hN q)

end Visit

end GI.Quartic.OrdinaryRAM.Regular.Comparison.Last

