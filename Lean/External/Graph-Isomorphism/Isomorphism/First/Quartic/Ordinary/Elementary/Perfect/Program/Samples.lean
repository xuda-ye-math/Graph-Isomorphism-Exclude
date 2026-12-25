module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import Isomorphism.First.Enumeration.Table.Computes
public import GIReduce.Bound.Enumeration.Ordinary.Controller
public import Isomorphism.First.Quartic.Ordinary.Elementary.Perfect.Program.Price

@[expose] public section

/-!
# One compiler input for the entire installed orbit family

Validity is used only to prove agreement with the prescribed log.
The RAM reads the four displayed fields of `Cost.PlaysOn`, never the
semantic sample, its answers, or its proofs.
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

structure Sample {ρ : Tables.Rates} (T : ∀ d, 5 ≤ d → Tables.Reduction ρ d) where
  u : Source
  rate : u.s.a.t.rates = ρ
  actual : HEq u.s.a.S.tables (T u.s.a.d u.s.a.hd)
  valid : u.Valid

namespace Sample

variable {ρ : Tables.Rates} {T : ∀ d, 5 ≤ d → Tables.Reduction ρ d}

theorem plays (good : TableRAM.EnumerationComputes T Timing.work) :
    Cost.PlaysOn (fun z : Sample T => z.u.programSource) := by
  intro α Γ x hd _ hw input
  dsimp only [Source.programSource,Cost.source] at hd hw input ⊢
  have h := Fields.read (u := fun i => (x i).u) input
  exact h.play hw good (fun i => (x i).rate) (fun i => (x i).actual) hd
    (fun i => (x i).valid) (fun i => (x i).u.readChart)

end Sample

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Perfect
