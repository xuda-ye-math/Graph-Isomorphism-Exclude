module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Prime.Job
public import GIReduce.Vector.Execution.Tree

@[expose] public section

/-!
# The weighted prime-field dialogue with computed child bases

The policy supplies the same seed on every retained position. Its track
is used in the proof of that identity. Physical packets still consist
only of the ordered data of the current prime-field job.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.SingleExponential

open GI.Position.Batches.Mixed GI.RAM.ShortRead

structure Job where
  B : Prime.Base
  A : Vector.Enumeration.Guide B.ι B.P B.t
  policy : B.policy = some A
  aux : GI.Auxiliary.Solver.{0,0} (ZMod B.p)
  z : Vector.State.{0} B.G B.P (ZMod B.p) A.W

namespace Job

variable (j : Job)

abbrev x : Prime.Job := ⟨j.B, j.z.N, j.z.size.trans j.A.W.depth⟩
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

def children : List Job :=
  (j.z.calls j.B.e j.aux j.ops).map fun y => { j with z := y }

theorem cover_eq (h : j.tracked) : j.x.a.C = j.z.roster := by
  change Local.Policy.rule j.B.policy j.N = _
  rw [j.policy]
  exact j.A.rule_eq j.z h

theorem plan_eq : j.plan = j.z.solve j.aux j.B.e j.ops :=
  j.z.execute_eq j.B.e j.aux j.ops

theorem children_eq : j.children =
    (j.z.children j.B.e j.service).map fun y => { j with z := y } := by
  unfold children service
  rw [j.z.calls_eq j.B.e j.aux j.ops]

end Job
end GI.RAM.First.Quartic.Inflation.Affine.Mixed.SingleExponential
