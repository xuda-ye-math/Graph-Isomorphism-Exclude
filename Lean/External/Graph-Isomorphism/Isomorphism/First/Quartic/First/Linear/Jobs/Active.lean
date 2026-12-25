module

public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.Packet
public import GIReduce.Abelian.Types.Ordinary.Quartic.Bounds
public import GIReduce.Abelian.Types.Ordinary.Quartic.OrbitLayout
public import GIReduce.Abelian.Types.Ordinary.Quartic.PrincipalLayout

@[expose] public section

/-!
# Encoding the actual children of an active equation

The comparison and the kernel probe share the vector format. The
comparison can present zero vectors. The probe fixes the identity in
the operator space. Both preliminary cases send their actual ordered
charts, including the denominator from the preceding probe.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs

open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration GI.Tasks

variable {d e k : ℕ} {j : Internal d} {R : Frame j} {t : Raised.Plan} {hd : 5 ≤ d}

open GI.Faithful.Ordinary.Elementary GI.Faithful.Ordinary.Elementary.LinearSolver
open scoped IsMulCommutative GI.Faithful.Layer.Slice

attribute [local instance] Task.typeDecidable Task.typeFintype

def principal (L : GI.Faithful.Ordinary.Frame.Enumeration.Linear R t hd k) :
    ∀ w : Question L.equation, Packet w.Reply
  | .compare a x y =>
    vectorPacket (L.task.comparisonFrame L.frame a)
      (L.task.comparisonInput L.frame L.equation.source.inside L.equation.live L.exact a)
      j.measure x y
  | .probe a =>
    let one := (1 : (GI.Abelian.Types.component a).operators)
    vectorPacket (L.task.probeFrame L.frame a)
      (L.task.kernelInput L.frame L.equation.source.inside L.equation.live a)
      j.measure one one
  | .preliminary b y _ =>
    let q := L.task
    let F := L.frame
    let u := L.equation.source.inside
    let a := L.equation.live
    chartPacket (q.principalDirect F u a L.exact b)
      (q.principalLayout F u a L.exact b) (q.principalGenerators F u a)
      (q.top F).range.subtype j.measure (q.gamma F).length y

def linear (z : (LinearSolver.jobs R t e hd k).Job) : Packet z.data.question.Reply :=
  principal (R := R) (t := t)
    ⟨z.data.base,z.data.frame,z.data.exact,z.data.scope,z.data.equation,z.data.inside⟩
    z.data.question

set_option maxHeartbeats 800000 in
def orbit (z : Orbit.Job R t e hd k) : Packet z.data.Reply :=
  let q := z.data.task
  let F := z.data.frame
  let w := z.data.seed
  chartPacket z.data.presentation (q.orbitLayout F w) z.data.input.gens
    (q.top F).range.subtype j.measure (q.gamma F).length z.data.request

end GI.Quartic.Large.Linear.Jobs
