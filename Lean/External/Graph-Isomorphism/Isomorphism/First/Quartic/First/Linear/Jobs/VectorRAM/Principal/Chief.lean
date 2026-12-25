module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import GITheory.FPT.Classification
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Principal.Matrix
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Relative

@[expose] public section

/-!
# The relative leaf is a projected chief table and a scalar correction

The projection inherits the ordered permutation domain. Only its image
is required to obey the composition-factor restriction. The chief table
retains the full kernel of the module action.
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

namespace Board

variable (z : Board A)

open GI.Vector.Affine.Frame.Coordinate
open GI.Faithful.Ordinary.TopPrincipal

variable (p : z.C.child.VectorPair)

def point : Affine.Terminal.RelativePoint z.y.x.d where
  hd := z.y.x.hd
  p := z.y.x.parent.p
  P := z.y.x.parent.P
  M := z.C.child
  m := z.y.x.parent.n
  u := z.u
  view := z.v
  C := z.D.series
  main := z.model
  y := p

def chiefGrid : Grid z.y where
  M := z.C.child
  embed := z.child
  view := z.v
  bounded := z.C.bounds z.b.bounds
  t := (z.point p).grid
  visible := Principal.visible (z.point p).engine p
    (z.y.x.y.problem.denote.comp z.child.into) z.child.fixed
    (z.child.fixed.trans (z.point p).fixed)
  small := Principal.Enumeration.measure (z.point p).engine (z.C.bounds z.b.bounds) p

abbrev raw := ((z.chiefGrid p).service.body.run z.root.respond)

theorem valid : (z.point p).grid.Good (Fintype.card z.y.x.parent.P) (z.raw p) :=
  z.root.valid (z.chiefGrid p).service

theorem ask_eq :
    z.ask p = .charge (Fourth.fee (z.point p).engine p)
      ((z.chiefGrid p).service.body.bind (fun a => .done (GI.Vector.Affine.Frame.Coordinate.finish z.D.series.simple p a))) := by
  rfl

theorem leaf_log :
    z.root.log (z.ask p) = (z.chiefGrid p).log := by
  rw [z.ask_eq]
  exact z.root.log_map (z.chiefGrid p).service.body (GI.Vector.Affine.Frame.Coordinate.finish z.D.series.simple p)

theorem leaf_answer :
    (z.ask p).run z.root.respond = GI.Vector.Affine.Frame.Coordinate.finish z.D.series.simple p (z.raw p) := by
  rw [z.ask_eq]
  change Query.run z.root.respond
    ((z.chiefGrid p).service.body.bind (fun a => .done (GI.Vector.Affine.Frame.Coordinate.finish z.D.series.simple p a))) = _
  erw [Query.run_bind]
  rfl

theorem settled : GI.Vector.Affine.Frame.Chief.Settled z.D.series :=
  GI.Vector.Affine.Frame.Chief.last_search z.y.simple z.b.positive

end Board

end Screen

end Endgame

end GI.Quartic.Large.Linear.Jobs.VectorRAM

