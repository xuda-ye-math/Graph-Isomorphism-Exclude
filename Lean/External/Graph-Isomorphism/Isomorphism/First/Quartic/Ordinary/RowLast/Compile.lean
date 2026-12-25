module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import Isomorphism.First.Enumeration.Table.Computes
public import GIReduce.Bound.Enumeration.Ordinary.Controller
public import Isomorphism.First.Quartic.Ordinary.RowLast.Combine
public import Isomorphism.First.Quartic.Ordinary.RowLast.Price

@[expose] public section

/-!
# Choosing the late program once

The auxiliary table may depend on the degree. The rates, the exit
exponent and the polynomial allowance of this program do not. Both
entry shapes will be instantiated from this same statement.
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
open GI.Quartic.Large.Linear.Engine (Traversal)
open GI.RAM.QuarticJoined (Pipeline)


theorem compile {r : Tables.Rates} {T : ∀ d, 5 ≤ d → Tables.Reduction r d}
    (compute : TableRAM.EnumerationComputes T Timing.work) (k : ℕ) (W : Traversal) (power : ℕ)
    {cap : ℕ → ℕ} (poly : Poly cap) :
    ∃ routine : Routine, ∀ (t : Raised.Plan) (v : Visit t) (layer : Routine) (N : ℕ),
      t.rates = r → power = Invocation.rowExitPower t →
      Sample.domain T v.recorded → v.a.credit ≤ N →
      v.recorded.wideSize + space (layer.fee N) v.recorded.v.length ≤ cap N →
      Start v.plan routine k (layer.fee N) N := by
  obtain ⟨A,p,price⟩ := monomial poly
  obtain ⟨s,run⟩ := Layers.Source.NextWide.compileBounded (Sample.replay compute) k A p
  obtain ⟨pass,gives⟩ := RowTrial.compile r k
  let b : Budget := ⟨k,s,pass,W,power,cap,poly⟩
  obtain ⟨B,q,total⟩ := monomial b.total_poly
  refine ⟨⟨b.code,B,q⟩,?_⟩
  intro t v layer N rates hp hs hN bound
  have hn := (by decide : 1 ≤ 2).trans (v.a.two hN)
  have impl : RowTrial.Gives t.rates b.k b.pass := by rw [rates]; exact gives
  have replay : v.Replays b (space (layer.fee N) v.recorded.v.length) N :=
    run v.recorded hs v.issues v.site.visible.question (RowFocus.answer v.site) v.recorded_eq
      N _ (bound.trans (price N hn))
  have hz : v.recorded.wideSize ≤ b.cap N := (Nat.le_add_right _ _).trans bound
  exact v.start (b := b) (v.deliver impl hp hN replay hz) (total N hn)

end GI.Quartic.OrdinaryRAM.Regular.Comparison.Last

