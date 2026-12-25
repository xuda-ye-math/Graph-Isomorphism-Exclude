module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import GITheory.FPT.Classification
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Principal.Cell
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Conjugation
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Chief.Projection
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Chief.Refine.Run

@[expose] public section

/-!
# Reading a principal board from the live affine packet

The affine chief refinement computes the last projection, including the
ordered representatives. Its output supplies both the row action of every
generator and the two projected vectors at an addressed pair.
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

open Layers
open Affine.Induced

structure Known (Γ : Context α) (z : α → Board A) : Prop where
  input : Given Γ (fun i => (z i).y)
  source : Word Γ (fun i => Elimination.row (z i).b.M.coords.tests (z i).pair.source)
  target : Word Γ (fun i => Elimination.row (z i).b.M.coords.tests (z i).pair.target)

variable {z : α → Board A}

namespace Known

variable (h : Known Γ z)

include h

theorem pull {Δ : Context β} (e : β → α) (a : Γ.Key → Δ.Key)
    (he : ∀ i b, Δ.val (a i) b = Γ.val i (e b)) :
    Known Δ (fun i => z (e i)) :=
  ⟨h.input.pull e a he,h.source.pull e a he,h.target.pull e a he⟩

theorem reindex (e : β → α) : Known (Γ.reindex e) (fun i => z (e i)) :=
  h.pull e id (fun _ _ => rfl)

theorem data : Affine.Data Γ (M := fun i => (z i).b.M)
    (fun i => (z i).b.act) (fun i => (z i).b.x) :=
  h.input.affine

theorem last : Affine.Principal.Recorded Γ (M := fun i => (z i).b.M)
    (fun i => (z i).b.act) (fun i => (z i).C) :=
  Affine.ChiefScan.projection h.data (fun i => (z i).b.view)
    (fun i => (z i).y.simple) (fun i => (z i).b.positive) Affine.ChiefScan.refine

theorem length : Num Γ (fun i => (z i).C.reps.length) :=
  count h.data (fun i => (z i).b.view) h.last

theorem permuted :
    PermList Γ (fun i => (z i).b.M.gens.map (z i).C.outer.toPerm) := by
  let l := fun i => (z i).b.M.gens
  let n := fun i => (l i).length
  have g := Atom.Probe.entries (l := l) (f := fun i => (z i).b.act)
    h.data.perms h.data.degree
  apply Atom.Probe.mapTables (l := l) (fun i => (z i).C.outer.toPerm)
    (Atom.Probe.count (l := l) (f := fun i => (z i).b.act) h.data.perms)
  exact outer (h.data.liftFin n) (fun i => (z i.1).b.view)
    (h.last.pull Sigma.fst some (fun _ _ => rfl)) (fun i => (l i.1).get i.2) g

variable (a b : ∀ i, (z i).Row)
    (ha : Num Γ (fun i => (a i).val)) (hb : Num Γ (fun i => (b i).val))

include ha in
theorem left : Word Γ (fun i => Elimination.row (z i).C.child.coords.tests
    ((z i).left (a i))) :=
  Affine.Induced.row h.data (fun i => (z i).b.view) h.last a ha (fun i => (z i).pair.source) h.source

include hb in
theorem right : Word Γ (fun i => Elimination.row (z i).C.child.coords.tests
    ((z i).right (b i))) :=
  Affine.Induced.row h.data (fun i => (z i).b.view) h.last b hb (fun i => (z i).pair.target) h.target

include ha hb in
theorem trivial : Num Γ (fun i => bit ((z i).trivial (a i) (b i))) :=
  anyZero (M := fun i => (z i).C.child) (fun i => (z i).left (a i))
    (fun i => (z i).right (b i)) (h.left a ha) (h.right b hb)

end Known

end Screen

end Endgame

end GI.Quartic.Large.Linear.Jobs.VectorRAM

