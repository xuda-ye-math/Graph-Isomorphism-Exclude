module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import Isomorphism.First.Enumeration.Table.Computes
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Visit

@[expose] public section

/-!
# Reducing execution to the chief scan and its homogeneous leaves
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.External

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open Layers

open GI.Faithful.Ordinary.Elementary GI.Faithful.Ordinary.Elementary.Completion
open GI.Faithful.Ordinary.TopPrincipal
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {r : Tables.Rates} {T : ∀ d, 5 ≤ d → Tables.Reduction r d}

/-- The record contains the child projection, generators and matrices.
The second condition concerns only the nonzero pairs at that child. -/
def PrincipalComputation (T : ∀ d, 5 ≤ d → Tables.Reduction r d) : Prop :=
  ∀ {α : Type} {Γ : Formula.Context α} (x : α → Visit)
    (y : ∀ i, (x i).t.frame.VectorPair),
    Ready Γ T (fun i => (x i).port) →
    Affine.Data Γ (M := fun i => (x i).t.frame) (fun i => (x i).u) (fun i => (x i).t.job) →
    Affine.Principal.Recorded Γ (M := fun i => (x i).t.frame)
       (fun i => (x i).u) (fun i => ((x i).D (y i)).last) ∧
      HandlesPairs Γ (fun i => (x i).board (y i))

namespace Visit

variable {α : Type} {Γ : Formula.Context α}

private theorem relay (good : TableRAM.EnumerationComputes T Timing.work) (z : α → Board)
    (A : ∀ i, (z i).s.Program (z i).b.M.Raw)
    (ha : ∀ i, (z i).plan = A i)
    (hr : (∀ i, (z i).s.valid (z i).plan) → Recorded Γ T z)
    (g : HandlesPairs Γ z) (hv : ∀ i, (z i).s.valid (A i)) :
    Plays Γ (fun i => (z i).s.trace (A i))
      (fun i => Jobs.response (z i).b.u ((A i).run (z i).s.f)) := by
  rw [← funext ha] at hv ⊢
  exact (hr hv).play good g

theorem play (good : TableRAM.EnumerationComputes T Timing.work) (compute : PrincipalComputation T) (x : α → Visit)
    (h : Fields Γ T (fun i => (x i).b)) :
    Plays Γ (fun i => (x i).b.log) (fun i => (x i).b.reply) := by
  apply h.play good
  intro β e v hv
  let y := fun i => (x (e i)).b.pair (v i) (hv i)
  intro pair A hh left right valid
  obtain ⟨last,handles⟩ := compute (Γ := Γ.reindex e) (fun i => x (e i)) y hh.ready hh.data
  exact relay (Γ := Γ.reindex e) good (fun i => (x (e i)).board (y i)) A
    (fun i => (x (e i)).board_eq (y i))
    (fun ok => ⟨hh.ready,hh.data,last,left,right,ok⟩) handles valid

end Visit

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.External
