module

public import GIReduce.Bound.Height.Equations.Copies
public import GIReduce.Bound.Ordinary.Elementary.Actual
public import GIReduce.Bound.Ordinary.Elementary.Homogeneous

@[expose] public section

/-!
# Active elementary equations

An active equation retains the original quotient and either a
nonzero linear transporter or a nonprincipal seed. The support
certificate compares every type to a slot of this same frame.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame

open GI.Faithful.Ordinary.Elementary GI.FiniteAlgebra GI.Height GI.Vector.Affine
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d k : ℕ} {j : Internal d} (F : Frame j) (hd : 5 ≤ d)

structure Equation (k : ℕ) where
  source : Call F hd k
  live : ¬ source.request.task.topOnly F
  shape : source.request.task.leaf.job.Shape

namespace Equation

variable {F hd} (x : F.Equation hd k)

abbrev Reply := x.source.request.task.Reply

abbrev Good := x.source.request.task.Good

def mass := Nat.clog 2 x.source.order

def Inside := x.source.Inside (F.partSlice (some false)) F.leftover

theorem supports (h : x.Inside) (a : x.source.request.task.Label F) :
    ∃ i, x.source.Supports x.live a i := x.source.has_support x.live a h

theorem linear (v : x.source.request.task.leaf.frame.V)
    (hv : x.source.request.task.leaf.job.origin = some v) :
    v ≠ 0 ∧ x.source.request.task.leaf.job.target + v ≠ 0 ∧
    x.source.request.task.leaf.job.solutions =
      {g | x.source.request.task.leaf.frame.action.act g v =
        x.source.request.task.leaf.job.target + v} :=
  x.source.request.task.linear_request x.source.request.large v hv

theorem perfect (w : x.source.request.task.leaf.job.Seed)
    (hn : ¬ Principal x.source.request.task.leaf.frame.action x.source.request.task.leaf.job.f) :
    w.core ≤ x.source.request.task.localImage F ∧ Group.IsPerfect w.core ∧
      MinimalNormal w.core ∧
      (∀ (K : Subgroup x.source.request.task.leaf.frame.action.left.range) [K.Normal],
        MinimalNormal K → K = w.core) ∧
      Silent x.source.request.task.leaf.frame.action x.source.request.task.leaf.job.f
        x.source.request.task.leaf.frame.action.left.ker :=
  x.source.request.task.perfect_request F w hn x.live

end Equation

end GI.Faithful.Ordinary.Frame
