module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Controller
public import Isomorphism.First.Quartic.Ordinary.Elementary.Cost.Arms

@[expose] public section

/-!
# Charging a top script to its live structural occurrence
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.External

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open Layers

open GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Enumeration
open GI.RAM.First GI.RAM.First.Image
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.Faithful.Ordinary.Elementary GI.Faithful.Ordinary.Elementary.Completion

/-- The live occurrence before the short service is moved back to its
unpromoted frame. All charges are incurred on this actual list. -/
structure Occurrence where
  a : Site
  x : Window a
  q : x.Question
  live : Live x q
  t : Ticket.Top q
  chosen : q.request.branch = .top t

namespace Occurrence

variable (z : Occurrence)

abbrev query := z.x.top.run z.q z.t
abbrev issued := z.query.requests z.a.f
abbrev ask := z.a.visible.question
abbrev answer (v : z.a.R.Request z.a.t.rules) := z.a.visible.answer v (z.a.f v)
abbrev log := z.issued.map (fun v => (z.ask v,z.answer v))
abbrev input := topWord z.a.j.measure z.q z.t
abbrev output := Jobs.response (z.q.request.task.top z.x.F).range.subtype (z.query.run z.a.f)
def sample := Cost.source z.a z.input z.output z.log

theorem log_length : z.log.length ≤ events z.a := by
  have h := z.live.chosen_count z.chosen
  rw [z.x.top_eq] at h
  rw [List.length_map]
  exact (Nat.le_add_left _ _).trans h

theorem paid {layer : Routine} {N : ℕ} {t₀ : Raised.Plan}
    (res : Cost.Resources z.a layer N) (bill : Cost.Charge z.a t₀ layer N) :
    z.sample.wideSize + layer.fee N ≤ Cost.price t₀ layer N := by
  apply Cost.pay_to res bill z.input z.output z.log (res.input z.live z.chosen) z.log_length
  intro p hp
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp hp
  exact (res.ordinary v).trans Cost.ordinal_le

end Occurrence

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.External
