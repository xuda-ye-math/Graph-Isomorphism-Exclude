module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import GITheory.FPT.Classification
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Small.Displacements
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Traversal.Run

@[expose] public section

/-!
# The initial affine equation

The permutation and linear-action columns are unchanged. Subtracting
the source from all its generator images and from the target gives
the remaining two columns in the same coordinates.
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

variable {x : α → Scene T}

namespace Input

open GI.RAM.Quartic.Elimination

variable (h : Input Γ x)

include h

theorem initial_offsets :
    Word Γ (fun i => (x i).rows ((x i).N.gens.map (x i).delta)) := by
  let l := fun i => (x i).N.gens
  let f := fun i g => cover (x i).N g
  let n := fun i => (l i).length
  have gens := h.core.data.columns.gens
  have ht := Atom.Probe.entries (l := l) (f := f) gens h.core.data.degree
  exact map_rows (p := fun i => (x i).y.prime) (V := fun i => (x i).N.V)
    (l := l) (cs := fun i => (x i).N.coords.tests) (fun i => (x i).delta)
    h.core.data.count ((h.liftFin n).displacement (fun z => (l z.1).get z.2) ht)

theorem equation :
    Affine.Data Γ (M := fun i => (x i).N) (fun i => cover (x i).N)
      (fun i => Descent.equation (x i).pair) := by
  have data := Split.Presentation.affine h.core.data
  exact ⟨data.prime,data.degree,data.width,data.perms,data.basis,h.initial_offsets,
    data.actions,h.subtract (fun i => (x i).pair.target) h.core.data.target⟩

end Input

end Endgame

end GI.Quartic.Large.Linear.Jobs.VectorRAM

