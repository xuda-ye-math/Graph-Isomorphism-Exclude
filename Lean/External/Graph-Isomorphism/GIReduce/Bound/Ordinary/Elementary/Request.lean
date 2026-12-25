module

public import GIReduce.Bound.Ordinary.Elementary.Top
public import GIReduce.Bound.Ordinary.Elementary.Pull
public import GIReduce.Bound.Ordinary.Elementary.Shape

@[expose] public section

/-!
# The residual service for a pair of large elementary sections

The top-only call acts directly on the available top. The other
calls retain the pair cover and distinguish nonzero linear transport
from a nonprincipal equation with an active perfect core. In all
three cases both affine orbits exceed the local enumeration cap.
-/

namespace GI.Faithful.Ordinary.Elementary

open GI.Faithful.Layer GI.Vector.Affine GI.FiniteAlgebra.Transport
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d k : ℕ} {j : Internal d} {hd : 5 ≤ d}
    {B U : Slice (j.single hd).J} [v : B.VectorLayer U]
    (q : Task B U k) (F : Ordinary.Frame j)

/-- Probe a simple affine orbit only up to the single-exponential cutoff. -/
abbrev scanCap (d n : ℕ) := (Scales.mk d).W * n

abbrev cap (j : Internal d) (hd : 5 ≤ d) := scanCap d (j.single hd).measure

/-- The existing charge also covers this shorter traversal. -/
abbrev scanAllowance (j : Internal d) (hd : 5 ≤ d) := projectedCap d (j.single hd).measure

theorem cap_le : cap j hd ≤ scanAllowance j hd :=
  Nat.mul_le_mul_right _ (Scales.mk d).W_le_F

theorem cap_pos : 0 < cap j hd :=
  Nat.mul_pos (Nat.pow_pos (by decide : 0 < 2)) ((by decide : 0 < 16).trans_le (j.single hd).min_measure)

def Task.through (he : F.Exact) (z : q.leaf.job.Shape) (h : q.topOnly F) :
    q.leaf.job.Through (q.top F) where
  lift := q.liftTop F
  exact_lift := q.liftTop_exact F
  silent := z.silent_of_kills q.leaf.simple ((q.topOnly_iff F).mp h)
  bounded := q.top_class F he

inductive Branch (q : Task B U k) (F : Ordinary.Frame j) where
  | top (t : q.leaf.job.Through (q.top F))
  | active (shape : q.leaf.job.Shape) (ha : ¬ q.topOnly F)

namespace Branch

variable {q F}

def Reply : Branch q F → Type
  | .top t => t.frame.Raw
  | .active _ _ => q.Reply

def Good : (w : Branch q F) → w.Reply → Prop
  | .top t => t.job.Good
  | .active _ _ => q.Good

def restore : (w : Branch q F) → w.Reply → q.Reply
  | .top t => t.pull
  | .active _ _ => id

theorem restore_good (w : Branch q F) (r : w.Reply) (h : w.Good r) :
    q.Good (w.restore r) := by
  cases w with
  | top t => exact t.pull_good r h
  | active _ _ => exact h

end Branch

structure Request (F : Ordinary.Frame j) (B U : Slice (j.single hd).J)
    [B.VectorLayer U] (k : ℕ) where
  task : Task B U k
  large : task.leaf.job.WideOrbit (cap j hd)
  branch : Branch task F

namespace Request

variable {F} (r : Request F B U k)

abbrev Reply := r.branch.Reply

def Good := r.branch.Good

def mass := r.task.mass

def restore := r.branch.restore

theorem restore_good (a : r.Reply) (h : r.Good a) : r.task.Good (r.restore a) :=
  r.branch.restore_good a h

end Request

abbrev Service (F : Ordinary.Frame j) (B U : Slice (j.single hd).J)
    [B.VectorLayer U] (k : ℕ) := ∀ r : Request F B U k, r.Reply

abbrev Dialogue (F : Ordinary.Frame j) (B U : Slice (j.single hd).J)
    [B.VectorLayer U] (k : ℕ) := Query (fun r : Request F B U k => r.Reply)

end GI.Faithful.Ordinary.Elementary
