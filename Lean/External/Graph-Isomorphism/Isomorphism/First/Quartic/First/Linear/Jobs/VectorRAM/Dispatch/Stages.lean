module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import GITheory.FPT.Classification
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Dispatch.Visible

@[expose] public section

/-!
# Physical contracts for the two genuine continuations

The linear branch receives two visible nonzero vectors. The other
branch receives a visible perfect section. Both run within the original
short-answer channel. The orbit and first-section tests have already
been implemented on the input packet.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.Large.Linear.Jobs.VectorRAM

open GI.RAM GI.RAM.Formula GI.Quartic.OrdinaryRAM
open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration GI.Tasks
open GI.Faithful.Ordinary.Elementary GI.Faithful.Ordinary.Elementary.LinearSolver
open scoped IsMulCommutative GI.Faithful.Layer.Slice

attribute [local instance] Task.typeDecidable Task.typeFintype

variable {d e k : ℕ} {hd : 5 ≤ d} {t : Raised.Plan} {U : Installation t e hd k}
    {j : Internal d} {R : Frame j}

open GI.Vector.Homogeneous (Relative)

namespace Endgame

open GI.RAM.First GI.RAM.First.Image
open GI.Quartic.Model.Reduced.Installed
open GI.Faithful.Ordinary.Frame.Enumeration.Model (plan width budgetGrants)
open GI.Quartic.Model.Installed (localPlan)
open GI.Vector.Homogeneous GI.Vector.Homogeneous.Terminal

variable {main : GI.CFSG.Factors} {α β : Type} {Γ : Context α}

open GI.Bound GI.Tables
variable {T : Schedule}

open GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic
open GI.Vector.Homogeneous.Relative
open GI.Position.Batches
open GI.FiniteAlgebra

open GI.Quartic.OrdinaryRAM.Regular

namespace Screen

variable {A : Settings T} {y : α → Case A}

open GI.RAM.Quartic.Elimination

def LinearStage (A : Settings T) : Prop :=
  ∀ {α : Type} {Γ : Context α} (y : α → Case A), Given Γ y →
    Num Γ (fun i => (y i).x.size) →
    ∀ p : ∀ i, (y i).b.M.VectorPair,
      Word Γ (fun i => row (y i).b.M.coords.tests (p i).source) →
      Word Γ (fun i => row (y i).b.M.coords.tests (p i).target) →
      Layers.Plays Γ (fun i => (y i).root.log ((y i).linear (p i)).body)
        (fun i => (y i).emits ((y i).linear (p i)).body)

def SeedStage (A : Settings T) : Prop :=
  ∀ {α : Type} {Γ : Context α} (y : α → Case A), Given Γ y →
    Num Γ (fun i => (y i).x.size) →
    ∀ (w : ∀ i, (y i).b.x.Seed)
      (hn : ∀ i, ¬ GI.Vector.Affine.Principal (y i).b.M.action (y i).b.x.f),
      Affine.Seed.Input Γ (M := fun i => (y i).b.M)
        (fun i => (y i).b.act) (fun i => (y i).b.x) w →
      Layers.Plays Γ (fun i => (y i).root.log ((y i).perfect (w i) (hn i)).body)
        (fun i => (y i).emits ((y i).perfect (w i) (hn i)).body)

namespace Given

variable (h : Given Γ y) (size : Num Γ (fun i => (y i).x.size))

include h size

theorem linear (run : LinearStage A) (w : ∀ i, PLift (y i).Wide)
    (v : ∀ i, (y i).b.M.V) (hv : ∀ i, (y i).b.x.origin = some (v i))
    (he : ∀ i, (y i).outcome = .inr (.linear (v i) (hv i),w i)) :
    Layers.Plays Γ (fun i => (y i).log) (fun i => (y i).answer) := by
  let p := fun i => (y i).vectors (w i).down (v i) (hv i)
  have aux := fun i => (y i).origin (w i) (v i) (hv i) (he i)
  exact (run y h size p (h.affine.originRow v hv) (h.affine.shiftedRow v hv)).congr
    (fun i => (aux i).1.symm) (fun i => (aux i).2.symm)

theorem perfect (run : SeedStage A) (w : ∀ i, PLift (y i).Wide)
    (s : ∀ i, (y i).b.x.Seed)
    (hn : ∀ i, ¬ GI.Vector.Affine.Principal (y i).b.M.action (y i).b.x.f)
    (he : ∀ i, (y i).outcome = .inr (.perfect (s i) (hn i),w i))
    (word : Word Γ (fun i => (y i).shapeWord (.perfect (s i) (hn i)))) :
    Layers.Plays Γ (fun i => (y i).log) (fun i => (y i).answer) := by
  have aux := fun i => (y i).section_eq (w i) (s i) (hn i) (he i)
  exact (run y h size s hn (h.seed s hn word)).congr
    (fun i => (aux i).1.symm) (fun i => (aux i).2.symm)

end Given

end Screen

end Endgame

end GI.Quartic.Large.Linear.Jobs.VectorRAM

