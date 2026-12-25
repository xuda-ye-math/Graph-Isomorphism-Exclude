module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Controller
public import Isomorphism.First.Quartic.Ordinary.Elementary.Perfect.Program.Length

@[expose] public section

/-!
# A uniform price for the orbit transcript

Only the reply tape is accumulated by the replay compiler. Ordinary
replies already fit the ordinary port. The chart reply is compact in
the degree of the marked cover, bounded by the orbit counts.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Perfect

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open GI.RAM.First GI.RAM.First.Image
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Enumeration
open GI.Faithful.Ordinary.Elementary.Task GI.Tasks

namespace Source

variable (u : Source)

def programSource := Cost.source u.s.a u.input (u.lastWord u.readChart) (u.fullLog u.readChart)

variable {layer : Routine} {N : ℕ} (res : Cost.Resources u.s.a layer N)
include res

theorem chart_width : u.dim ≤ Cost.width u.s.a.t N := by
  have h := res.perfect u.s.x u.s.q u.w u.hn
  exact (u.task.orbitCounts u.s.x.F u.w).bounds.2.2.2.2.2.2.trans h

theorem reply_bound (z : Bits × Bits) (hz : z ∈ u.fullLog u.readChart) :
    z.2.length ≤ Cost.allowance u.s.a.t N := by
  rcases List.mem_append.mp hz with h | h
  · obtain ⟨q,_,rfl⟩ := List.mem_map.mp h
    exact (res.ordinary q).trans Cost.ordinal_le
  · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
    exact Cost.response_le u.Cover.subtype (u.readChart r)
      (u.chart_good r hr res.valid).2 (u.chart_width res)

theorem price {t₀ : Raised.Plan} (bill : Cost.Charge u.s.a t₀ layer N) (ok : u.Registered) :
    u.programSource.wideSize + layer.fee N ≤ Cost.price t₀ layer N :=
  Cost.pay_to res bill u.input (u.lastWord u.readChart) (u.fullLog u.readChart)
    (res.input u.s.live u.selected) (u.log_length ok) (u.reply_bound res)

end Source

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Perfect
