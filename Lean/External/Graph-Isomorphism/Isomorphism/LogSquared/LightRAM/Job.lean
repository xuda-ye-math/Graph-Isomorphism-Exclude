module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Process.Return
public import GIReduce.Vector.Execution.Tree

@[expose] public section

/-!
# The weighted extension-field dialogue with computed child bases

The policy supplies the same seed on every retained position. Its track
is used in the proof of that identity. Each child retains its basis in the
original space. This lets the reader restrict the given projective
operators without treating their products as a genuine representation.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM

open GI.Position.Batches.Mixed GI.RAM.ShortRead

structure Job where
  B : Local.Setup
  A : Vector.Enumeration.Guide B.ι B.P B.t
  policy : B.policy = some A
  aux : GI.Auxiliary.Solver.{0,0} B.F
  z : Vector.State.{0} B.G B.P B.F A.W
  dim : ℕ
  frame : z.N.V →ₗ[B.F] (Fin dim → B.F)

namespace Job

variable (j : Job)

abbrev x : Local.Task := ⟨j.B, ⟨j.z.N, j.z.size.trans j.A.W.depth⟩⟩
abbrev N := j.z.N
abbrev ops := Operations.ofFieldBasis j.B.P j.B.e
abbrev act := j.x.act
abbrev tracked := j.A.Matches j.N j.z.T
abbrev plan := j.z.execute j.B.e j.aux j.ops
abbrev service := j.z.resolve j.aux j.B.e j.ops
abbrev answer := Pullback.reply j.act j.plan.answer
abbrev visits := j.z.executedVisits j.B.e j.aux j.ops
abbrev work := j.z.executedRequests j.B.e j.aux j.ops
abbrev expense := j.z.expense j.B.e j.aux j.ops

def plain (z : Vector.State.{0} j.B.G j.B.P j.B.F j.A.W) : Job :=
  { j with z := z, frame := 0 }

def erase := j.plain j.z

theorem cover_eq (h : j.tracked) : j.x.C = j.z.roster := by
  change Local.Policy.rule j.B.policy j.N = _
  rw [j.policy]
  exact j.A.rule_eq j.z h

theorem plan_eq : j.plan = j.z.solve j.aux j.B.e j.ops :=
  j.z.execute_eq j.B.e j.aux j.ops

end Job
end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM
