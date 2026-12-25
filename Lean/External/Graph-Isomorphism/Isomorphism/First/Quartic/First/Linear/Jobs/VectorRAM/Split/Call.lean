module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Split.Scene
public import GIReduce.Vector.Homogeneous.Quartic.Split.Reach

@[expose] public section

/-!
# Unfolding a split into the probe, table and attachment ports
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.Large.Linear.Jobs.VectorRAM.Split

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration GI.Tasks
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular
open GI.Quartic.OrdinaryRAM.Regular.Layers
open scoped IsMulCommutative GI.Faithful.Layer.Slice

export GI.Faithful.Ordinary.Frame.Quartic (cellFragment fullAttachPort)

namespace Script
export GI.Faithful.Ordinary.Frame.Quartic.Script (program series pairs collect collected Ask trace
  labels_full labels_nodup labels labels_length)
end Script

namespace Scene

variable (x : Scene)

abbrev B := family x.a.R x.t x.e x.hd x.k
abbrev node : x.B.Node := .inr x.z
abbrev go := x.a.P.recall x.node
abbrev many : 2 ≤ Fintype.card x.I := by
  rw [Fintype.card_fin]
  exact x.T.many

abbrev inc := vectorInclusion x.a.R x.t x.e x.hd x.k (GI.Faithful.Ordinary.Frame.Quartic.fullAttachments x.a.R x.t x.e)
abbrev aux := extraInclusion x.a.R x.t x.e x.hd x.k (GI.Faithful.Ordinary.Frame.Quartic.fullAttachments x.a.R x.t x.e)
abbrev J := x.A.Relations x.S x.base
abbrev Matrix := x.I → x.I → x.N.Clipped
abbrev fee := localWork x.t.other x.a.j
abbrev asks := Script.program x.fee x.A x.S x.base

abbrev probe := probeFragment x.inc x.U.S.models x.U.S.estimates x.U.h.paths
  x.A x.S x.c.job.bounded x.c.job.reached x.c.job.localMass x.node x.go x.c.label x.many x.base
abbrev row := cellFragment x.inc x.U.S.models x.U.S.estimates x.A x.S x.c.job.bounded
  x.c.job.reached x.c.job.localMass x.node x.go x.c.label x.pair x.many

abbrev edge := x.A.wide_edge x.T x.base x.U.S.models x.U.S.estimates
  (Mixed.factor_pos x.d x.e)

def task (r : x.J) (m : x.Matrix) : GI.Faithful.Ordinary.Frame.Quartic.FullAttachment x.a.R x.t x.e :=
  ⟨x.c.job,x.I,x.many,x.S,x.T.primitive,x.base,x.c.job.reached.extend x.edge,
    m,r.generators,r.short⟩

theorem lower (r : x.J) (m : x.Matrix) :
    Label.Step (x.task r m).profile.label (x.B.label x.node) := by
  rw [show x.B.label x.node = x.A.profile.label from x.c.label]
  exact x.edge.step

abbrev last (r : x.J) (m : x.Matrix) := fullAttachPort x.aux x.node (x.task r m) (x.lower r m)
abbrev stage := Script.series x.A x.S x.base x.pair x.go x.row x.last
abbrev relations := x.probe.body.run x.a.f
abbrev series := x.stage x.relations
abbrev cells : x.Matrix := fun i j => (x.row i j).body.run x.a.f
abbrev finalPort := x.last x.relations x.cells
abbrev attachment := x.task x.relations x.cells
abbrev script := Script.pairs x.A x.S x.base

theorem collected :
    (Script.collect x.N x.script).run (x.series.answer x.a.f) = x.cells :=
  Script.collected x.A x.S x.base x.pair x.go x.row x.last x.relations x.a.f

end Scene

end GI.Quartic.Large.Linear.Jobs.VectorRAM.Split
