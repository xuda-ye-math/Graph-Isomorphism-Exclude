module

public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.AttachRAM.Compare
public import Isomorphism.First.Quartic.First.Linear.Jobs.AttachRAM.Packet
public import Isomorphism.First.Quartic.First.Linear.Jobs.AttachRAM.First

@[expose] public section

/-!
# The simultaneous presentation for an attachment call

The module factors and the synchronized chart come from the actual
base rows. The physical chart packet numbers them in attachment order.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs.AttachRAM

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration GI.Tasks
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular
open GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.Abelian.Preliminary GI.Service GI.RAM.ShortRead.Pullback
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.Large.Linear.Engine
open ChartRAM GI.Height

namespace Scene

variable (x : Scene)

variable (c : GeneratorCoset x.q.Top)

theorem ordered : (x.q.C x.gate).rows.Nodup := by
  rw [x.q.rowOrder]
  exact List.nodup_ofFn.mpr x.q.orderIndex.symm.injective

abbrev factors := x.q.child.problem.baseFactors x.a.system x.a.base x.q.child.pair
abbrev supported := x.q.child.problem.baseView_supported x.a.system x.a.base x.q.child.pair
abbrev kernels := x.q.child.problem.roster_hidden x.a.system x.a.base x.a.relations
  x.gate.2 x.q.child.pair

def trial : Trial where
  d := x.q.d
  hd := x.hd
  n := x.q.chartDegree
  s := x.q.dimension
  H := x.q.Cover
  Q := x.q.Top
  I := x.a.labels
  C := x.q.C x.gate
  L := x.q.L x.gate
  B := x.q.basis x.gate
  measure := x.q.j.measure
  copies := x.q.fiberRoots.length
  r := x.q.normalized x.gate c
  nodup := x.ordered
  gen := (x.q.roster x.gate).chartGens_eq x.q.rowView
  mask := x.q.chartMask x.gate c
  G := x.factors.Ambient
  K := x.q.child.problem.fullFactors x.a.system x.a.base
  q := GI.Abelian.Types.Projection.Rows.Roster.quotient x.q.rowView x.factors x.supported
  π := x.factors.top
  e := x.factors.product
  valid := (x.q.roster x.gate).valid x.q.rowView x.factors x.supported x.kernels
  action := x.q.chartView_eq x.gate
  degree := Nat.le_add_right _ _
  linked := (x.q.roster x.gate).linked x.q.rowView x.factors x.supported x.kernels
  masked := (x.q.roster x.gate).masked x.q.rowView
  gamma := x.q.child.problem.sync_class x.a.system x.a.base x.q.child.pair
  onto := x.factors.top_onto
  moves := x.factors.moves
  uniform := fun _ _ => ⟨MulEquiv.refl _⟩
  U := x.q.child.problem.projectNumbered x.a.system
  top := rfl

theorem clipped : (x.trial c).C.EmptyClip := (x.q.roster x.gate).empty_clip x.q.rowView

end Scene

end GI.Quartic.Large.Linear.Jobs.AttachRAM
