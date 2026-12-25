module

public import Isomorphism.LogSquared.BlockRAM.Scene
public import GIReduce.Bound.LogSquared.VectorEntry.Split

@[expose] public section

/-! # The probe, block queries and attachment at a split -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3400
set_option maxHeartbeats 850000

namespace GI.Quartic.Large.Linear.Jobs.VectorRAM.WideSplit

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration GI.Tasks
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular
open GI.Quartic.OrdinaryRAM.Regular.Layers
open scoped IsMulCommutative GI.Faithful.Layer.Slice
open GI.LogSquared.Wide.Wire.Payload (Host)
open GI.LogSquared.Wide.VectorEntry.Carrier (atJob pairQuery)
open GI.LogSquared.Wide

open GI.LogSquared.Wide.VectorEntry (cellFragment fullAttachPort probeFragment)

namespace Script
export GI.Faithful.Ordinary.Frame.Quartic.Script (program pairs collect collect_run pairs_full Ask trace
  labels_full labels_nodup labels labels_length)
end Script
namespace Scene
variable (x : Scene)
abbrev B := x.a.tree
abbrev node : x.B.Node := .inr x.z
abbrev go := x.a.P.recall x.node
abbrev many : 2 ≤ Fintype.card x.I := by
  rw [Fintype.card_fin]
  exact x.T.many

abbrev inc := ((VectorEntry.vectors x.a.x.F x.e).inl (VectorEntry.fullAttachments x.a.x.F x.e)).trans
  (Stages.remaining (R := x.a.x.F) (e := x.e) (hd := x.hd))
abbrev aux := ((VectorEntry.vectors x.a.x.F x.e).inr (VectorEntry.fullAttachments x.a.x.F x.e)).trans
  (Stages.remaining (R := x.a.x.F) (e := x.e) (hd := x.hd))
abbrev action := VectorEntry.split x.main x.inc x.aux x.fee x.N x.A x.c.job.bounded
  x.c.job.sourced x.c.job.roots x.c.job.reached x.c.job.localMass x.node x.go x.c.label
  x.c.mass x.pair x.c.finish x.c.sound x.T

abbrev J := x.A.Relations x.S x.base
abbrev Matrix := x.I → x.I → x.N.Clipped
abbrev asks := Script.program x.fee x.A x.S x.base

abbrev probe := probeFragment x.main x.inc x.A x.S x.c.job.bounded x.c.job.sourced
  x.c.job.reached x.c.job.localMass x.node x.go x.c.label x.many x.base
abbrev row := cellFragment x.inc x.main.factors x.main.outer_estimates x.A x.S x.c.job.bounded
  x.c.job.sourced x.c.job.reached x.c.job.localMass x.node x.go x.c.label x.pair x.many

abbrev edge := x.A.wide_edge x.T x.base x.main.factors x.main.outer_estimates
  (Track.width_pos x.d x.e)

def task (r : x.J) (m : x.Matrix) : VectorEntry.FullAttachment x.a.x.F x.e :=
  ⟨x.c.job,x.I,x.many,x.S,x.T.primitive,x.base,x.c.job.reached.extend x.edge,
    m,r.generators,r.short⟩

theorem lower (r : x.J) (m : x.Matrix) :
    Label.Step (x.task r m).profile.label (x.B.label x.node) := by
  rw [show x.B.label x.node = x.A.profile.label from x.c.label]
  exact x.edge.step

abbrev last (r : x.J) (m : x.Matrix) := fullAttachPort x.aux x.node (x.task r m) (x.lower r m)
abbrev stage := VectorEntry.Ordered.series x.A x.S x.base x.pair x.go x.row x.last
abbrev relations := x.probe.body.run x.a.f
abbrev series := x.stage x.relations
abbrev cells : x.Matrix := fun i j => (x.row i j).body.run x.a.f
abbrev finalPort := x.last x.relations x.cells
abbrev attachment := VectorEntry.Carrier.attach (x.task x.relations x.cells)
abbrev script := Script.pairs x.A x.S x.base

theorem collected :
    (Script.collect x.N x.script).run (x.series.answer x.a.f) = x.cells :=
  by
    funext a b
    exact Script.collect_run _ _ _ _ (Script.pairs_full x.A x.S x.base _ _)

end Scene

end GI.Quartic.Large.Linear.Jobs.VectorRAM.WideSplit
end
