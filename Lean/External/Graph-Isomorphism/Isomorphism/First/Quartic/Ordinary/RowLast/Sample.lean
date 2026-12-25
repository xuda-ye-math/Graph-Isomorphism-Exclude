module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import Isomorphism.First.Enumeration.Table.Computes
public import GIReduce.Bound.Enumeration.Ordinary.Controller
public import GITheory.Bound.Enumeration.Scale
public import Isomorphism.First.Quartic.Ordinary.RowLast.Visit

@[expose] public section

/-!
# The short prefix is a replayable tape

The tape stops after the last table comparison, without requesting
the ordinary child. Its answer carries the root only on success.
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

def suffix : Option v.x.Ready → List v.port.Task
  | none => []
  | some l => (v.x.process l).requests v.a.f

abbrev issues := v.x.settle.requests v.a.f ++ v.suffix v.x.settled

theorem suffix_eq (z : Option v.x.Ready) :
    (v.suffix z).map v.port.io = v.x.follow z := by
  cases z <;> rfl

theorem issues_eq : v.issues.map v.port.io = v.x.script := by
  rw [issues,List.map_append,v.suffix_eq]
  rfl

def recorded : Layers.Source where
  d := v.d
  hd := v.hd
  v := v.plan.root
  answer := v.x.deposit
  log := v.x.script

theorem recorded_eq :
    v.issues.map (fun q => (v.site.visible.question q,RowFocus.answer v.site q)) =
      v.recorded.log :=
  v.issues_eq

end Visit

structure Sample (r : Tables.Rates) where
  plan : Raised.Plan
  v : Visit {plan with rates := r}

namespace Sample

variable {r : Tables.Rates} {U : ∀ d, 5 ≤ d → Tables.Reduction r d}

def domain (U : ∀ d, 5 ≤ d → Tables.Reduction r d) (z : Layers.Source) :=
  ∃ a : Sample r, a.v.U.S.tables = U a.v.d a.v.hd ∧ a.v.recorded = z

theorem play {α : Type} {Γ : Formula.Context α} (b : α → Sample r) (compute : TableRAM.EnumerationComputes U Timing.work)
    (actual : ∀ i, (b i).v.U.S.tables = U (b i).v.d (b i).v.hd)
    (hd : Num Γ (fun i => (b i).v.recorded.d))
    (hw : Num Γ (fun i => Timing.work (b i).v.recorded.d))
    (hv : Word Γ (fun i => (b i).v.recorded.v)) :
    Plays Γ (fun i => (b i).v.recorded.log) (fun i => (b i).v.recorded.answer) := by
  dsimp only [Visit.recorded] at hd hw hv ⊢
  have root : Word Γ (fun i => (b i).v.x.row.visible) :=
    hv.congr (fun i => (b i).v.root)
  have h : Rows.Measured Γ (fun i => (b i).v.x.row) := Rows.Measured.read
    (x := fun i => (b i).v.x.row) hd hw root
    (fun i => (b i).v.positive) (fun i => (b i).v.pointwise) heightOperations
  have ports : Ports Γ (fun i => (b i).v.port) U :=
    ⟨fun i => (b i).v.hd,actual,compute,fun i => (b i).v.U.S.correct,h.data.parameter,
      h.scale,h.data.measure.put,fun i => (b i).v.a.hf⟩
  exact RowTrial.deposit (x := fun i => (b i).v.x) ports h root

theorem replay (compute : TableRAM.EnumerationComputes U Timing.work) : Layers.Source.NextWide (domain U) := by
  intro α Γ x pre rem real split hd _ hw hv saved
  choose a actual eq using fun i => real i
  have run := play a compute actual
    (hd.congr (fun i => congrArg Layers.Source.d (eq i).symm))
    (hw.congr (fun i => congrArg (fun u : Layers.Source => Timing.work u.d) (eq i).symm))
    (hv.congr (fun i => congrArg Layers.Source.v (eq i).symm))
  have log := fun i => (split i).trans (congrArg Layers.Source.log (eq i).symm)
  exact (run.next pre rem log saved).congr fun i =>
    congrArg (fun b => event b (rem i)) (congrArg Layers.Source.answer (eq i))

end Sample

end GI.Quartic.OrdinaryRAM.Regular.Comparison.Last
