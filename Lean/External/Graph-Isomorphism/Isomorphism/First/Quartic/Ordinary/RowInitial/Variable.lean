module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import Isomorphism.First.Enumeration.Table.Computes
public import GIReduce.Bound.Enumeration.Ordinary.Controller
public import GITheory.Bound.Enumeration.Scale
public import Isomorphism.First.Quartic.Ordinary.RowInitial.First

@[expose] public section

/-!
# A single replay formula across different local plans

The installed ordinary calls may use different allowances for the
auxiliary vector reductions as the degree changes. The comparison
only reads the common table reduction, the measure and the data of
the current ticket. The other fields of a plan can therefore vary
inside one input family.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.OrdinaryRAM.Regular.Comparison.Initial

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration
open Layers

open GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.Faithful.Linked
open RowFocus

variable {t : Raised.Plan} {T : ∀ d, 5 ≤ d → Tables.Reduction t.rates d}

structure Sample (r : Tables.Rates) where
  plan : Raised.Plan
  v : Visit {plan with rates := r}

namespace Sample

variable {r : Tables.Rates} {U : ∀ d, 5 ≤ d → Tables.Reduction r d}

def domain (U : ∀ d, 5 ≤ d → Tables.Reduction r d) (z : Layers.Source) :=
  ∃ a : Sample r, a.v.U.S.tables = U a.v.d a.v.hd ∧ a.v.recorded = z

theorem replay (compute : TableRAM.EnumerationComputes U Timing.work) : Layers.Source.NextWide (domain U) := by
  intro α Γ x pre rem real split hd _ hw hv saved
  choose a actual eq using fun i => real i
  let v := fun i => (a i).v
  have h : Rows.Measured Γ (fun i => (v i).x) := Rows.Measured.read
    (hd.congr (fun i => congrArg Layers.Source.d (eq i).symm))
    (hw.congr (fun i => congrArg (fun u : Layers.Source => Timing.work u.d) (eq i).symm))
    (hv.congr (fun i => (congrArg Layers.Source.v (eq i).symm).trans (v i).payload))
    (fun i => (v i).entry.positive) (fun i => (v i).hp) heightOperations
  have ports : Ports Γ (fun i => (v i).port) U :=
    ⟨fun i => (v i).hd,actual,compute,fun i => (v i).U.S.correct,h.data.parameter,
     h.scale,h.data.measure.put,fun i => (v i).a.hf⟩
  let := fun i => (v i).equality
  have run := RowFocus.dispatch (fun i => (v i).port) ports
    (fun i => (v i).D) (fun i => (v i).options) (fun i => (v i).passes)
    (fun _ => 1) (fun i => ((v i).x.s.offsetAction (v i).w)⁻¹)
    (h.diagonal heightOperations) (Scan.Table.identity (h.count heightOperations))
    (h.offset heightOperations)
  have log := fun i => (split i).trans
    ((congrArg Layers.Source.log (eq i).symm).trans (v i).log)
  exact (run.next pre rem log saved).congr fun i =>
    congrArg (fun b => event b (rem i)) ((v i).output.symm.trans
      (congrArg Layers.Source.answer (eq i)))

end Sample
end GI.Quartic.OrdinaryRAM.Regular.Comparison.Initial

