module

public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Matching.Call

@[expose] public section

/-!
# A physical script for matching

Only a successful pair of tests reaches the table port. On a
rejection the final tag is already known. On success the list of
requests is unchanged by decoding the answer in the chart.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.Large.Linear.Jobs.ChartRAM

open GI.RAM GI.RAM.First GI.RAM.Formula GI.RAM.First.Image GI.Faithful
open GI.Abelian.Preliminary GI.Service GI.Abelian.Heavy.Compute.Central

open GI.Faithful.Ordinary GI.RAM.ShortRead.Pullback
open GI.Quartic.OrdinaryRAM.Regular GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.OrdinaryRAM.Regular.RowFocus (Port Ports)

namespace Matching

namespace Call

variable {r : Tables.Rates} (u : Call r) (hs : u.same = true)
    (ok : (u.pair hs).test = true)

include hs ok in
theorem accept_log : u.log = u.port.log (u.localRun hs ok) := by
  unfold log program
  rw [dite_eq_left hs,dispatch,dite_eq_left ok,Port.log_bind]
  exact List.append_nil _

include hs ok in
theorem accept_word :
    u.word = reply u.x.X.cover (u.decode hs (u.port.output (u.localRun hs ok))) := by
  unfold word program
  rw [dite_eq_left hs,dispatch,dite_eq_left ok,Port.output,GI.Query.run_bind]
  rfl

theorem unequal (hne : u.same ≠ true) : u.log = [] ∧ u.word = [false] := by
  unfold log word program
  rw [dite_eq_right hne]
  exact ⟨rfl,rfl⟩

theorem reject (hn : (u.pair hs).test ≠ true) : u.log = [] ∧ u.word = [false] := by
  unfold log word program
  rw [dite_eq_left hs,dispatch,dite_eq_right hn]
  exact ⟨rfl,rfl⟩

end Call

variable {r : Tables.Rates} {α β : Type} {Γ : Context α}
    {T : ∀ d, 5 ≤ d → Tables.Reduction r d} {u : α → Call r}

namespace Known

variable (h : Known Γ u T)
include h

theorem success (hs : ∀ i, (u i).same = true)
    (ok : ∀ i, ((u i).pair (hs i)).test = true) :
    Plays Γ (fun i => (u i).log) (fun i => (u i).word) := by
  let : ∀ i, DecidableEq ((u i).GroupAt (hs i)) :=
    fun i => ((u i).pair (hs i)).faithful.decidableEq
  let D := fun i => (u i).pair (hs i)
  let z := fun i => (u i).port.output ((u i).localRun (hs i) (ok i))
  have hw := RowFocus.dispatch (fun i => (u i).port) h.ports D
    (fun i => (u i).access (hs i)) ok (fun _ => 1) (fun i => (u i).x.shift)
    (h.data hs) (Scan.Table.identity (h.control.size.mul h.control.width)) h.control.shift
  have final : Plays Γ (fun i => (u i).port.log ((u i).localRun (hs i) (ok i)))
      (fun i => reply (u i).x.X.cover ((u i).decode (hs i) (z i))) := by
    apply Plays.finish hw
    intro β e recv
    exact (h.control.reindex e).result (fun i => (u (e i)).U) (fun i => (u (e i)).hu)
      (fun i => (u (e i)).M) (fun i => (u (e i)).hM) (fun i => hs (e i))
      (h.ports.degree.reindex e) (fun i => z (e i)) recv
  exact final.congr (fun i => ((u i).accept_log (hs i) (ok i)).symm)
    (fun i => ((u i).accept_word (hs i) (ok i)).symm)

theorem compare (hs : ∀ i, (u i).same = true) :
    Plays Γ (fun i => (u i).log) (fun i => (u i).word) := by
  apply Plays.cases (h.test hs)
  · exact (h.reindex Subtype.val).success (fun i => hs i.val) (fun i => i.property)
  exact (Plays.done (Word.bit _ false)).congr
    (fun i => ((u i.val).reject (hs i.val) i.property).1.symm)
    (fun i => ((u i.val).reject (hs i.val) i.property).2.symm)

theorem run : Plays Γ (fun i => (u i).log) (fun i => (u i).word) := by
  apply Plays.cases h.same
  · exact (h.reindex Subtype.val).compare (fun i => i.property)
  exact (Plays.done (Word.bit _ false)).congr
    (fun i => ((u i.val).unequal i.property).1.symm)
    (fun i => ((u i.val).unequal i.property).2.symm)

end Known
end Matching
end GI.Quartic.Large.Linear.Jobs.ChartRAM


