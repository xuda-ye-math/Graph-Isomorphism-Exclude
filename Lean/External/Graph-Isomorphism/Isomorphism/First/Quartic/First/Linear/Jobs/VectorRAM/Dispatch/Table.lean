module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Uniform
public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import GITheory.FPT.Classification
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Dispatch.Hint
public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Lifted.Transfer
public import GIMachine.Quartic.Affine.Induced.Numbered
public import Isomorphism.First.Quartic.Ordinary.Elementary.Perfect.Grid.Packet

@[expose] public section

/-!
# One table on any current affine subframe

The permutation domain and its ordering are inherited from the
root. The generator list belongs to the current group. This distinction
is needed both for the perfect-section screen and for the two tables
of the principal continuation.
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

open GI.Quartic.TableRAM.Lifted (Link)

structure Grid (y : Case A) where
  M : y.root.Frame
  embed : y.root.Sub M
  view : Affine.Descent.View M ((cover y.x.N).comp embed.into)
  bounded : M.Bounds y.x.size
  t : Tables.Input M.G
  visible : Visible (y.x.y.problem.denote.comp embed.into) t
  small : t.measure (Relative.presentation M) ≤
    Principal.Enumeration.size.eval (Scales.mk y.x.d).P y.x.size

namespace Grid

variable {y : Case A} (z : Grid y)

abbrev act := (cover y.x.N).comp z.embed.into
abbrev localData := Relative.presentation z.M
abbrev service := (A y.x).uniform z.embed z.bounded z.t z.visible z.small
abbrev packet := (TablePacket.display z.act z.M.gens z.t).encode
abbrev log := y.root.log z.service.body
abbrev reply := Solvable.reply z.act (z.service.body.run y.root.respond)

theorem numbered : z.localData.action = z.act := z.view.numbered_eq

theorem packet_eq : z.packet = (z.t.packet z.localData).encode := by
  change (TablePacket.display z.act z.M.gens z.t).encode = _
  rw [← z.numbered]
  rfl

def link : Link where
  main := (Setup.site (x := y.x)).S.models
  d := y.x.d
  s := y.x.parent.n
  m := Principal.Enumeration.size.eval (Scales.mk y.x.d).P y.x.size
  n := y.x.size
  r := AffineSolve.Enumeration.rates (A y.x).baseRate
  hd := y.x.hd
  G := z.M.G
  H := y.x.N.G
  L := y.x.y.problem.G
  R := z.localData
  T := y.coverData
  i := z.embed.into
  μ := y.x.y.problem.denote
  injective := z.embed.inj
  same g := DFunLike.congr_fun z.numbered.symm g
  full := z.embed.full
  t := z.t
  hg := y.x.y.problem.bounded
  hv := z.visible
  size := z.small
  f := y.root.respond
  script := y.root.issue

abbrev Installed := z.link.task = z.service.body

theorem installed {y : Case (Scene.setup (main := main))} (z : Grid y) :
    z.Installed := by
  dsimp only [Installed,link,Link.task,Link.inner,TableRAM.Lifted.Channel.task,service,
    Setup.uniform,Lift.Enumeration.tablesUniform,Stage.widen,Lift.Enumeration.tablesRaw,Lift.Enumeration.stageRaw,Scene.setup,
    localData,Case.coverData]
  rfl

end Grid

end Screen

end Endgame

end GI.Quartic.Large.Linear.Jobs.VectorRAM

