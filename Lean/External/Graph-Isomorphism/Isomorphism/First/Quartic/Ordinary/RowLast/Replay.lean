module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Controller
public import Isomorphism.First.Quartic.Ordinary.RowLast.Sample
public import Isomorphism.First.Quartic.Ordinary.RowLast.Budget
public import Isomorphism.First.Quartic.Ordinary.RowInitial.Compile

@[expose] public section

/-!
# Size of the final state of the short script

The submitted script returns a failure marker or the data needed by
the meeting. Its input and all replies are already included in the
wide size, so register growth bounds its state without any extra
assumptions on the answers to individual subqueries.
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

open Layers
namespace Visit

variable (v : Visit t)

abbrev Replays (b : Budget) (n N : ℕ) :=
  ElementaryControl.ConfinedRun v.site.visible v.site.f b.k v.d b.short v.recorded.v
    v.recorded.answer v.issues n N

theorem register_bound {a : Site} {b : Budget} {n N : ℕ} (w : Layers.Source)
    (issues : List (a.R.Request a.t.rules))
    (hs : issues.map (fun q => (a.visible.question q,RowFocus.answer a q)) = w.log)
    (h : ElementaryControl.ConfinedRun a.visible a.f b.k a.d b.short w.v w.answer issues n N)
    (hz : w.wideSize ≤ b.cap N) : w.answer.length ≤ b.state N := by
  obtain ⟨j,run,hj⟩ := h [] (Nat.zero_le _)
  rw [held_empty,held_empty] at run
  have g := ActiveCharges.growth run (witness b.k a.d) (i := 0)
    (by change 0 ≠ 34+b.k; omega)
  have hx : w.v.length ≤ w.wideSize := by
    simp only [Layers.Source.wideSize]
    omega
  have hy : ∀ q ∈ issues, (RowFocus.answer a q).length ≤ w.wideSize := by
    intro q hq
    have mem : (a.visible.question q,RowFocus.answer a q) ∈ w.log := by
      rw [← hs]
      exact List.mem_map_of_mem (f := fun t =>
        (a.visible.question t,RowFocus.answer a t)) hq
    exact (Initial.entry_bound _ mem).trans (Nat.le_add_left _ _)
  exact (g _ hx hy).1.trans (Nat.add_le_add hz hj)

theorem result_bound {b : Budget} {n N : ℕ} (h : v.Replays b n N)
    (hz : v.recorded.wideSize ≤ b.cap N) :
    v.recorded.answer.length ≤ b.state N :=
  register_bound (a := v.site) (b := b) v.recorded v.issues v.recorded_eq h hz

end Visit

end GI.Quartic.OrdinaryRAM.Regular.Comparison.Last

