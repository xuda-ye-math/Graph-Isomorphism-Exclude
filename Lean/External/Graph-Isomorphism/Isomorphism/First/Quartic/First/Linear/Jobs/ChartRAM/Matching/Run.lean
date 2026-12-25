module

public import Isomorphism.First.Enumeration.Table.Computes
public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Matching.Exact

@[expose] public section

/-!
# Matching over one fixed table implementation

Different frame descriptions may use propositionally equal rate
records. Transport along this equality changes neither the actual
trace nor the answer. No record of rates is read from the chart.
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

open GI.Bound GI.Tasks GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Enumeration

namespace Call

variable {r s : Tables.Rates} (u : Call r)

def atRates (e : r = s) : Call s where
  x := u.x
  U := u.U
  hu := u.hu
  M := u.M
  hM := u.hM
  j := u.j
  F := u.F
  c := u.c
  table := e ▸ u.table
  f := u.f
  header := u.header
  p := u.p
  access := by subst s; exact u.access

theorem log_eq (e : r = s) : (u.atRates e).log = u.log := by subst s; rfl
theorem word_eq (e : r = s) : (u.atRates e).word = u.word := by subst s; rfl
theorem table_eq (e : r = s) : HEq (u.atRates e).table u.table := by subst s; rfl
theorem correct_eq (e : r = s) (h : u.table.Correct) :
    (u.atRates e).table.Correct := by subst s; exact h

end Call

namespace Stage

variable {α : Type} {Γ : Context α} {r : Tables.Rates}
    {T : ∀ d, 5 ≤ d → Tables.Reduction r d}
    (a : α → Stage) (selected : ∀ i, (a i).x.C.selected = true)
    (rates : ∀ i, (a i).t.rates = r)

include rates
theorem run (run : TableRAM.EnumerationComputes T GI.Quartic.OrdinaryRAM.Timing.work)
    (actual : ∀ i, HEq (a i).T (T (a i).x.d (a i).hd))
    (given : Given Γ (fun i => (a i).x))
    (header : Word Γ (fun i => (a i).header))
    (good : ∀ i (q : (a i).R.Request (a i).t.rules), q.val.Good ((a i).f q)) :
    Plays Γ (fun i => ((a i).call (selected i)).log)
      (fun i => ((a i).call (selected i)).word) := by
  let u := fun i => (a i).call (selected i)
  let w := fun i => (u i).atRates (rates i)
  have ht (i) : (w i).table = T (a i).x.d (a i).hd := by
    refine eq_of_heq (HEq.trans ?_ (actual i))
    exact (u i).table_eq (rates i)
  have hp : Known Γ w T := ⟨given.control selected,
    ⟨fun i => (a i).hd,ht,run,fun i => (u i).correct_eq (rates i) (a i).correct,
      given.degree,given.work,header,good⟩⟩
  exact hp.run.congr (fun i => (u i).log_eq (rates i)) (fun i => (u i).word_eq (rates i))

end Stage
end Matching
end GI.Quartic.Large.Linear.Jobs.ChartRAM


