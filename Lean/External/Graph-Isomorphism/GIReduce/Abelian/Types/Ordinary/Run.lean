module

public import GIReduce.Abelian.Types.Ordinary.Chart
public import GIReduce.Abelian.Types.Principal

@[expose] public section

/-!
# From an active principal equation to its concrete requests

The origin of the principal cocycle determines the target pair.
The original permutation cover, top, local domains, ordered kernel
generators and the highest-dimensional frame are all supplied by
the elementary task.
-/

namespace GI.Faithful.Ordinary.Elementary.Task

open GI.Faithful.Layer GI.Vector.Affine GI.Abelian.Types
open GI.Vector.Affine.Frame.Types
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d k : ℕ} {j : Internal d} {hd : 5 ≤ d}
    {B U : Slice (j.single hd).J} [v : B.VectorLayer U]
    (q : Task B U k) (F : Ordinary.Frame j)
    (hu : U.group ≤ F.kernel) (ha : ¬ q.topOnly F) (he : F.Exact)

open GI.FiniteAlgebra.Transport

abbrev LinearTicket := GI.Vector.Affine.Frame.Types.Ticket q.leaf.frame (q.gamma F)
  (q.orbitProjection F) (q.principalChart F hu ha)

abbrev LinearReplies := Replies q.leaf.frame (q.gamma F) (q.orbitProjection F)
  (q.principalChart F hu ha)

abbrev LinearProgram := Program q.leaf.frame (q.gamma F) (q.orbitProjection F)
  (q.principalChart F hu ha)

variable (x : q.leaf.frame.V) (g : q.LinearReplies F hu ha)

def runLinear : q.LinearProgram F hu ha q.Reply :=
  (GI.Vector.Affine.Frame.Types.principal q.leaf.frame (q.gamma F)
    q.leaf.simple q.leaf.positive (q.orbitProjection F) (q.principalChart F hu ha)
    (q.orbitNumbered F he) x (q.leaf.job.target + x)).bind fun z => .done z.data

theorem linear_trace :
    (q.runLinear F hu ha he x).requests g =
      (GI.Vector.Affine.Frame.Types.principal q.leaf.frame (q.gamma F)
        q.leaf.simple q.leaf.positive (q.orbitProjection F) (q.principalChart F hu ha)
        (q.orbitNumbered F he) x (q.leaf.job.target + x)).requests g := by
  rw [runLinear,Query.requests_bind,Query.requests,List.append_nil]

theorem linear_budget :
    GI.Vector.Affine.Frame.Types.Ticket.Budget ((q.runLinear F hu ha he x).requests g)
      (Nat.card (q.Label F) ^ 2) := by
  rw [q.linear_trace]
  exact principal_budget _ _ _ _ _ _ _ _ _ _

def LinearBefore : Prop := Before q.leaf.frame (q.gamma F) q.leaf.simple q.leaf.positive
  (q.orbitProjection F) (q.principalChart F hu ha) g (q.runLinear F hu ha he x)

def LinearReady (y : q.PrincipalRequest F hu ha) : Prop :=
  y.Normalized (q.principalInterpret F hu ha) ((q.orbitProjection F).top q.leaf.frame.action)
    ((q.orbitProjection F).kernelProduct q.leaf.frame.action) ∧
    y.Full (q.principalInterpret F hu ha)

theorem linear_ready (h : q.LinearBefore F hu ha he x g) (y : q.PrincipalRequest F hu ha)
    (hy : .preliminary y ∈ (q.runLinear F hu ha he x).requests g) :
    q.LinearReady F hu ha y := by
  rw [LinearBefore,Before,q.linear_trace] at h
  rw [q.linear_trace] at hy
  exact principal_ready _ _ _ _ _ _ _ _ _ _ h y hy

theorem linear_correct (hx : q.leaf.job.origin = some x) (h : q.LinearBefore F hu ha he x g)
    (hr : ∀ y, .preliminary y ∈ (q.runLinear F hu ha he x).requests g →
      q.LinearReady F hu ha y → y.Good (q.principalInterpret F hu ha) (g (.preliminary y))) :
    q.Good ((q.runLinear F hu ha he x).run g) := by
  rw [LinearBefore,Before,q.linear_trace] at h
  simp only [q.linear_trace] at hr
  rw [runLinear,Query.run_bind,Query.run]
  refine ⟨?_,Frame.Clipped.short _⟩
  rw [q.leaf.job.linear_fiber hx]
  exact principal_exact _ _ _ _ _ _ _ _ _ _ h hr

end GI.Faithful.Ordinary.Elementary.Task
