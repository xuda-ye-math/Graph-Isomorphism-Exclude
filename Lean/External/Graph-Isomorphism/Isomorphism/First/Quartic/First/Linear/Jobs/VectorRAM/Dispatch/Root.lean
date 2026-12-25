module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Descent
public import GIReduce.Bound.Enumeration.Ordinary.Uniform
public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import GITheory.Bound.Enumeration.Scale
public import GITheory.FPT.Classification
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Traversal.Run
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Terminal.Choose

@[expose] public section

/-!
# Instantiating the actual large-index dialogue

The simple solver and its table service are the ones installed by
the ambient invocation. Each command uses the original budgeted
conversion, and the converted short calls are issued in order.
-/

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

open scoped GI.Quartic.OrdinaryRAM.Timing

noncomputable section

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

namespace Setup

variable {x : Scene T} (a : Setup x)

abbrev denominator : Descent.Denominator x.N x.y.problem.denote :=
  ⟨x.S.relations,x.S.relations_exact,x.S.relations_length⟩

abbrev tableWork := Lift.uniformWork a.baseRate Principal.Enumeration.size a.work a.calls
abbrev tableCalls := Lift.calls a.r Principal.Enumeration.size

abbrev uniform : TablesAt x.N x.y.problem.denote x.size (AffineSolve.Enumeration.rates a.baseRate)
    (Principal.Enumeration.size.eval (Scales.mk x.d).P x.size)
    (a.tableWork.eval (GI.Enumeration.workScale x.d) x.size)
    (a.tableCalls.eval (Scales.mk x.d).P x.size) :=
  Lift.Enumeration.tablesUniform (r' := AffineSolve.Enumeration.rates a.baseRate) a.get x.N x.y.problem.denote x.hd x.y.problem.bounded
  x.y.bounded Principal.Enumeration.size a.baseRate a.work a.calls a.price.bits a.price.operation
  a.price.work a.price.calls le_rfl

abbrev principal : Descent.Enumeration.PrincipalAt x.N x.y.problem.denote x.size
    (AffineSolve.Enumeration.rates a.baseRate) (Principal.Enumeration.work a.tableWork) (Principal.calls a.tableCalls) :=
  Principal.Enumeration.run x.hd (site (x := x)).S.models a.uniform
  (denominator (x := x))

abbrev simple : Descent.Enumeration.Simple x.N x.y.problem.denote x.size (AffineSolve.Enumeration.rates a.baseRate)
    (Nonprincipal.Enumeration.directWork (Principal.Enumeration.work a.tableWork) a.tableWork)
    (Nonprincipal.simpleCalls (Principal.calls a.tableCalls) a.tableCalls) :=
  Descent.Enumeration.directScreens x.hd (site (x := x)).S.models a.principal
  (TablesAt.restrict a.uniform ((AffineSolve.fullFits x.y.bounded.large).trans
    (Principal.Enumeration.size_le x.d x.y.bounded.large)))

def root (ordered : x.N.points.Nodup) : Traversal.Root where
  q := x.parent
  hd := x.hd
  n := x.size
  bounded := x.y.bounded
  sourced := x.sourced
  ordered := ordered
  r := AffineSolve.Enumeration.rates a.baseRate
  w := Nonprincipal.Enumeration.directWork (Principal.Enumeration.work a.tableWork) a.tableWork
  c := Nonprincipal.simpleCalls (Principal.calls a.tableCalls) a.tableCalls
  denominator := denominator
  simple := a.simple
  respond := Query.induced (Terminal.convert a.limits) x.a.f
  issue z := ((Terminal.convert a.limits z).requests x.a.f).map (direct x.a)
  correct z hw := Terminal.convert_projected a.limits x.a.f z hw (fun u _ => x.a.hf u)

theorem log (ordered : x.N.points.Nodup) :
    a.overflow.log = (a.root ordered).log ((a.root ordered).solve x.pair).body := by
  change ((a.affine.body.substitute (Terminal.convert a.limits)).requests x.a.f).map
    (direct x.a) = _
  rw [Query.requests_substitute,List.map_flatMap]
  rfl

theorem answer (ordered : x.N.points.Nodup) :
    a.overflow.answer = Solvable.reply (cover x.N)
      (((a.root ordered).solve x.pair).body.run (a.root ordered).respond) := by
  change vectorReply x.N ((a.affine.body.substitute (Terminal.convert a.limits)).run x.a.f) = _
  rw [Query.run_substitute]
  rfl

end Setup

end Endgame

end GI.Quartic.Large.Linear.Jobs.VectorRAM
