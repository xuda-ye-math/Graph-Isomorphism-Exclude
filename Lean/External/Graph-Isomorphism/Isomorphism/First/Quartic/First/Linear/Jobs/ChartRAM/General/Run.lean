module

public import Isomorphism.First.Enumeration.Table.Computes
public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.General.Local
public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.General.Exact

@[expose] public section

/-!
# Exact dialogue for a selected joint comparison

The two tests use the visible chart. Only their joint success
enters the focused dialogue. The return is recovered by pulling
the projected board coset back to the original action.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.Large.Linear.Jobs.ChartRAM

open GI.RAM GI.RAM.First GI.RAM.Formula GI.RAM.First.Image GI.Faithful
open GI.Abelian.Preliminary GI.Service GI.Abelian.Heavy.Compute.Central

open GI.RAM.ShortRead.Pullback GI.Quartic.OrdinaryRAM.Regular.Layers

open GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Tasks GI.Height GI.Quartic.Large.Linear.Engine
open GI.Faithful.Ordinary.Frame.Enumeration
open GI.Quartic.OrdinaryRAM

open GI.Quartic.OrdinaryRAM.Regular

open GI.Quartic.OrdinaryRAM.Regular.RowFocus (Port Ports)
open GI.Bound

namespace General

variable {α β : Type} {Γ : Context α} {r : Tables.Rates}
    {T : ∀ d, 5 ≤ d → Tables.Reduction r d} {a : α → Stage}
    {rates : ∀ i, (a i).t.rates = r}

structure Known (Γ : Context α) (a : α → Stage) (rates : ∀ i, (a i).t.rates = r)
    (T : ∀ d, 5 ≤ d → Tables.Reduction r d) : Prop where
  control : Control Γ (fun i => (a i).y)
  ports : Ports Γ (fun i => (a i).port (rates i)) T

namespace Known

variable (h : Known Γ a rates T)
include h

theorem reindex (e : β → α) :
    Known (Γ.reindex e) (fun i => a (e i)) (fun i => rates (e i)) T :=
  ⟨h.control.reindex e,h.ports.reindex e⟩

theorem same : Num Γ (fun i => bit ((a i).same = true)) :=
  h.control.jointCommon (fun i => (a i).x.U) (fun i => (a i).x.top)

theorem data (hs : ∀ i, (a i).same = true) :
    GI.RAM.Quartic.Focus.PairData Γ (fun i => (a i).pair (hs i)) :=
  h.control.joint (fun i => (a i).x.U) (fun i => (a i).x.top) hs h.ports.degree

theorem test (hs : ∀ i, (a i).same = true) :
    Num Γ (fun i => bit (((a i).pair (hs i)).test = true)) :=
  (h.data hs).test

variable (hs : ∀ i, (a i).same = true)
    (ok : ∀ i, ((a i).pair (hs i)).test = true)

theorem focus : Plays Γ (fun i => ((a i).port (rates i)).log
    ((a i).transported (rates i) (hs i) (ok i)))
    (fun i => reply ((a i).pair (hs i)).cover
      (((a i).port (rates i)).output ((a i).transported (rates i) (hs i) (ok i)))) :=
  Joint.run (fun i => (a i).port (rates i)) h.ports
    (fun i => (a i).pair (hs i))
    (fun i => (a i).options (rates i) (hs i)) ok (fun i => (a i).y.shift)
    (h.data hs) (h.control.size.mul h.control.width) h.control.shift

theorem recover (z : ∀ i, Option (GeneratorCoset ((a i).groupAt (hs i))))
    (recv : Word Γ (fun i => reply ((a i).pair (hs i)).cover (z i))) :
    Word Γ (fun i => reply (a i).x.X.cover ((a i).decode (hs i) (z i))) :=
  h.control.joint_result (fun i => (a i).x.U) (fun i => (a i).x.top) hs h.ports.degree z recv

include hs ok in
theorem success : Plays Γ (fun i => (a i).log) (fun i => (a i).word) := by
  let port := fun i => (a i).port (rates i)
  let t := fun i => (a i).transported (rates i) (hs i) (ok i)
  let z := fun i => (port i).output (t i)
  have final : Plays Γ (fun i => (port i).log (t i))
      (fun i => reply (a i).x.X.cover ((a i).decode (hs i) (z i))) := by
    apply Plays.finish (h.focus hs ok)
    intro β e recv
    exact (h.reindex e).recover (fun i => hs (e i)) (fun i => z (e i)) recv
  exact final.congr (fun i => ((a i).accept_log (rates i) (hs i) (ok i)).symm)
    (fun i => ((a i).accept_word (rates i) (hs i) (ok i)).symm)

theorem compare (hs : ∀ i, (a i).same = true) :
    Plays Γ (fun i => (a i).log) (fun i => (a i).word) := by
  apply Plays.cases (h.test hs)
  · exact (h.reindex Subtype.val).success (fun i => hs i.val) (fun i => i.property)
  exact (Plays.done (Word.bit _ false)).congr
    (fun i => ((a i.val).reject (hs i.val) i.property).1.symm)
    (fun i => ((a i.val).reject (hs i.val) i.property).2.symm)

theorem run : Plays Γ (fun i => (a i).log) (fun i => (a i).word) := by
  apply Plays.cases h.same
  · exact (h.reindex Subtype.val).compare (fun i => i.property)
  exact (Plays.done (Word.bit _ false)).congr
    (fun i => ((a i.val).unequal i.property).1.symm)
    (fun i => ((a i.val).unequal i.property).2.symm)

end Known

theorem Stage.run (a : α → Stage) (rates : ∀ i, (a i).t.rates = r)
    (run : TableRAM.EnumerationComputes T GI.Quartic.OrdinaryRAM.Timing.work)
    (actual : ∀ i, HEq (a i).S.tables (T (a i).x.d (a i).hd))
    (given : Given Γ (fun i => (a i).x))
    (header : Word Γ (fun i => (a i).header))
    (good : ∀ i (q : (a i).R.Request (a i).t.rules), q.val.Good ((a i).f q)) :
    Plays Γ (fun i => (a i).log) (fun i => (a i).word) := by
  have ht (i) : ((a i).port (rates i)).T = T (a i).x.d (a i).hd :=
    eq_of_heq (HEq.trans ((a i).table_eq (rates i)) (actual i))
  have hp : Known Γ a rates T := ⟨given.control (fun i => (a i).selected),
    ⟨fun i => (a i).hd,ht,run,fun i => (a i).correct (rates i),
      given.degree,given.work,header,good⟩⟩
  exact hp.run

end General
end GI.Quartic.Large.Linear.Jobs.ChartRAM

