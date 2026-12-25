module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Controller
public import Isomorphism.First.Quartic.Ordinary.RowLast.Trace

@[expose] public section

/-!
# Charging only the two local phases

The fragment specification adds the number of requests made by each
child. These may be expensive. They all occur after the local script.
The final route either emits no child at all or reproduces every
request made by its single child in order, so its contribution can be
cancelled from the accounting inequality.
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

namespace Events

variable {a : Site}

def children (e : Events a) : ℕ :=
  (e.visits.map fun q => ((a.go q).requests a.f).length).sum

theorem cancel {e f : Events a} {m : ℕ} {qs : List (a.R.Request a.t.rules)}
    (eq : e = f.prepend qs) (h : e.asks.length ≤ m + e.children)
    (last : f.children ≤ f.asks.length) : qs.length ≤ m := by
  rw [eq] at h
  have he : (f.prepend qs).children = f.children := rfl
  rw [he,prepend,List.length_append] at h
  exact Nat.le_of_add_le_add_right (h.trans (Nat.add_le_add_left last _))

theorem route (x : Call a) :
    ((x.branch.visits a.f).map fun q => ((a.go q).requests a.f).length).sum ≤
      (x.branch.body.requests a.f).length := by
  unfold Call.branch Raised.route
  split
  · exact Nat.zero_le _
  · rename_i hn
    let y := a.go (x.child hn)
    change (y.requests a.f).length + 0 ≤ ((y.bind fun b => .done b).requests a.f).length
    erw [Query.requests_bind,Query.requests,List.append_nil]
    exact Nat.le_refl _

end Events

namespace Visit

variable (v : Visit t)

theorem last_count (z : Option v.x.Arrival) :
    (v.finish z).children ≤ (v.finish z).asks.length := by
  cases z with
  | none => exact Nat.zero_le _
  | some q =>
    simp only [Events.children,finish]
    exact Events.route (v.call q)

theorem total_count :
    (v.view v.initial).asks.length ≤ Raised.Late.calls (lateTable t) v.a.j +
      (v.view v.initial).children := by
  simp only [Events.children,view]
  exact v.initial.requests v.site.f True.intro

theorem local_count :
    v.issues.length ≤ Raised.Late.calls (lateTable t) v.a.j :=
  @Events.cancel _ _ v.site (v.view v.initial) (v.finish v.x.arrived)
    (Raised.Late.calls (lateTable t) v.a.j) v.issues v.trace v.total_count (v.last_count v.x.arrived)

end Visit

end GI.Quartic.OrdinaryRAM.Regular.Comparison.Last


