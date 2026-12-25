module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Split.Source
public import Isomorphism.First.Quartic.First.Linear.Jobs.Transport.Zero

@[expose] public section
set_option Elab.async false
set_option backward.proofsInPublic true

/-!
# The addresses of the probe and the nontrivial block subproblems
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

def vector (w : Bits) : Bits := true :: true :: Jobs.tag .vector w
def attach (w : Bits) : Bits := true :: true :: Jobs.tag .attachment w

namespace Scene

variable (x : Scene)

abbrev F (i : x.I) := x.A.blockFrame x.S i
abbrev relative (i : x.I) := x.A.child x.S i
abbrev sibling (i j : x.I) :=
  Jobs.Transport.Query.ofVector (x.F i) (x.relative i) x.a.j.measure
    (x.A.left x.S i x.pair) (x.A.right x.S i j x.pair)
abbrev baseChild := x.relative x.base
abbrev probeFrame := x.baseChild.probeFrame
abbrev probeTask := x.baseChild.probeInput
abbrev probeQuery := Jobs.Transport.Query.ofVector x.probeFrame x.probeTask x.a.j.measure
  x.baseChild.probePair.source x.baseChild.probePair.target

abbrev probePort := by
  have step := x.A.child_probe_edge x.U.S.models x.U.S.estimates x.S x.base
    (a := Mixed.factor x.d x.e) x.many
  have hm : x.probeTask.profile.mass ≤ 2 * x.a.R.maxLog :=
    (x.A.child_drop x.S x.base x.many).le.trans x.c.job.localMass
  exact vectorPort x.inc x.node x.probeFrame x.probeTask
    (x.A.child_probe_bounds x.U.S.models x.U.S.estimates x.U.h.paths x.c.job.reached x.S x.base
      x.c.job.bounded) (x.A.child_probe_roots x.S x.base x.c.job.bounded)
    (x.c.job.reached.extend step) hm x.baseChild.probePair
    (by rw [show x.B.label x.node = x.A.profile.label from x.c.label]; exact step.step)

abbrev probeReply : x.probeFrame.Raw := (x.go x.probePort.child).run x.a.f

theorem probe_good : x.baseChild.probePair.Good x.probeReply :=
  x.a.correct (x.B.next x.node x.probePort.child)

variable (i j : x.I) (hn : ¬(x.sibling i j).trivial)

def issue : (x.F i).VectorPair :=
  ⟨_,_,fun hx => hn (.inl hx),fun hy => hn (.inr hy)⟩

abbrev rowPort := by
  have step := x.A.child_edge x.S i x.U.S.models x.U.S.estimates
    (e := Mixed.factor x.d x.e) x.many
  exact vectorPort x.inc x.node (x.F i) (x.relative i)
    (x.A.blockFrame_bounds x.S i x.c.job.bounded) (x.A.child_roots x.S i x.c.job.bounded)
    (x.c.job.reached.extend step) (x.A.child_local x.S i x.c.job.localMass)
    (x.issue i j hn)
    (by rw [show x.B.label x.node = x.A.profile.label from x.c.label]; exact step.step)

abbrev childReply : (x.F i).Raw := (x.go (x.rowPort i j hn).child).run x.a.f

theorem child_good : (x.issue i j hn).Good (x.childReply i j hn) :=
  x.a.correct (x.B.next x.node (x.rowPort i j hn).child)

end Scene

end GI.Quartic.Large.Linear.Jobs.VectorRAM.Split
