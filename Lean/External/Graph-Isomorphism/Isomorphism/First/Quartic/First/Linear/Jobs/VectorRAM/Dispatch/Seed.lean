module

public import Isomorphism.SingleExponential.Ordinary.Selected
public import Isomorphism.First.Enumeration.Nonprincipal
public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Uniform
public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import GITheory.FPT.Classification
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Dispatch.Transfer
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Dispatch.Stages
public import Isomorphism.First.Quartic.Ordinary.Elementary.Perfect.Grid.Encoding

@[expose] public section

/-!
# The perfect-section terminal branch

The packet is assembled directly from the ordered affine generators and
the seed. No bound on the composition factors of the full cover is needed.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

open scoped GI.Quartic.OrdinaryRAM.Timing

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

open GI.Quartic.TableRAM.Lifted (Link)

def Case.seedGrid (y : Case A) (w : y.b.x.Seed)
    (hn : ¬ GI.Vector.Affine.Principal y.b.M.action y.b.x.f) : Grid y where
  M := y.b.M
  embed := y.b.i
  view := y.b.view
  bounded := y.b.bounds
  t := y.rows w hn
  visible := w.selected_visible y.simple hn (y.x.y.problem.denote.comp y.b.i.into) y.b.i.fixed
  small := (w.selected_measure y.simple hn y.b.bounds).trans
    ((AffineSolve.fullFits y.b.bounds.large).trans
      (Principal.Enumeration.size_le y.x.d y.b.bounds.large))

theorem Given.seedPacket (h : Given Γ y)
    (w : ∀ i, (y i).b.x.Seed)
    (hn : ∀ i, ¬ GI.Vector.Affine.Principal (y i).b.M.action (y i).b.x.f)
    (seed : Affine.Seed.Input Γ (M := fun i => (y i).b.M)
      (fun i => (y i).b.act) (fun i => (y i).b.x) w) :
    Word Γ (fun i => ((y i).seedGrid (w i) (hn i)).packet) := by
  by_cases hα : Nonempty α
  case neg => exact (Word.const Γ []).congr fun i => (hα ⟨i⟩).elim
  exact (seed.selectedRendered h.affine (fun i => (y i).simple) hn
    (Setup.site (x := (y hα.some).x)).S.models h.ambient.core.degree
    h.ambient.core.five h.ambient.core.scale).display seed.degree seed.perms

theorem Grid.seed (g : Grid.Computes A) : SeedStage A := by
  intro α Γ y h _ w hn seed
  exact g h (fun i => (y i).seedGrid (w i) (hn i)) (h.seedPacket w hn seed)

end Screen

end Endgame

end GI.Quartic.Large.Linear.Jobs.VectorRAM
