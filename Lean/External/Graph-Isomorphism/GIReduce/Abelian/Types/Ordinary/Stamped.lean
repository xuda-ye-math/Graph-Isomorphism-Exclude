module

public import GIReduce.Abelian.Types.Memo
public import GIReduce.Abelian.Types.Cover
public import GIReduce.Abelian.Types.Ordinary.Lengths

@[expose] public section

/-!
# The stamped program at an actual elementary task

The kernel answer on the trace supplies the invisible generators
of the direct chart. No extra denominator call is necessary.
-/

namespace GI.Faithful.Ordinary.Elementary.Task

open GI.Faithful.Layer GI.Vector.Affine GI.Abelian.Types
open GI.Vector.Affine.Frame.Types
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d k : ℕ} {j : Internal d} {hd : 5 ≤ d}
    {B U : Slice (j.single hd).J} [v : B.VectorLayer U]
    (q : Task B U k) (F : Ordinary.Frame j)
    (hu : U.group ≤ F.kernel) (ha : ¬ q.topOnly F) (he : F.Exact)

open GI.Bound GI.Tables GI.FiniteAlgebra.Transport

abbrev Mark := Marked q.leaf.frame (q.gamma F) (q.orbitProjection F)
  (q.principalChart F hu ha)
abbrev MarkReply := MarkedReply q.leaf.frame (q.gamma F) (q.orbitProjection F)
  (q.principalChart F hu ha)
abbrev MarkedService := ∀ z, q.MarkReply F hu ha z

def principalAnchor := anchor q.leaf.frame (q.gamma F) q.leaf.simple q.leaf.positive

variable (b : Tables.Answer (q.Γ F))

def principalDirect := directChart q.leaf.frame (q.gamma F)
  q.leaf.simple q.leaf.positive (q.orbitProjection F) (q.principalChart F hu ha)
  (q.orbitNumbered F he) b

def ProbeGood : Prop := Ticket.Good q.leaf.simple q.leaf.positive
  (Ticket.probe (D := q.orbitProjection F) (C := q.principalChart F hu ha)
    (q.principalAnchor F)) b

theorem principal_direct_valid (hb : q.ProbeGood F hu ha b) :
    (q.principalDirect F hu ha he b).Valid (q.principalInterpret F hu ha)
      ((q.orbitProjection F).top q.leaf.frame.action)
      ((q.orbitProjection F).kernelProduct q.leaf.frame.action) :=
  direct_valid _ _ q.leaf.simple q.leaf.positive _ _ _ _ hb

theorem principal_direct_lengths :
    (q.principalDirect F hu ha he b).roots.length = (q.typeList F).length * (q.gamma F).length ∧
    (q.principalDirect F hu ha he b).invisible.length ≤
      (q.typeList F).length * (q.linearCounts F hu ha).cover ^ 2 :=
  direct_lengths _ _ _ _ _ _ _ _

variable (x : q.leaf.frame.V) (g : q.MarkedService F hu ha)

def runStamped : Query (q.MarkReply F hu ha) q.Reply :=
  (stampRun q.leaf.frame (q.gamma F) q.leaf.simple q.leaf.positive
    (q.orbitProjection F) (q.principalChart F hu ha) (q.orbitNumbered F he) x
    (q.leaf.job.target + x)).bind fun z => .done z.data

def saved := memo q.leaf.frame (q.gamma F) q.leaf.simple q.leaf.positive
  (q.orbitProjection F) (q.principalChart F hu ha) g

def attachMemo := stamp q.leaf.frame (q.gamma F) (q.orbitProjection F)
  (q.principalChart F hu ha) (q.saved F hu ha g)

def readMarked := replay q.leaf.frame (q.gamma F) q.leaf.simple q.leaf.positive
  (q.orbitProjection F) (q.principalChart F hu ha) g

theorem stamped_run :
    (q.runStamped F hu ha he x).run g =
      (q.runLinear F hu ha he x).run (q.readMarked F hu ha g) := by
  rw [runStamped,runLinear,Query.run_bind,Query.run_bind,stamp_run]
  rfl

theorem stamped_trace :
    (q.runStamped F hu ha he x).requests g =
    ((q.runLinear F hu ha he x).requests (q.readMarked F hu ha g)).map (q.attachMemo F hu ha g) := by
  rw [runStamped,Query.requests_bind,Query.requests,List.append_nil,stamp_trace,q.linear_trace]
  rfl

theorem stamped_local : (q.runStamped F hu ha he x).localCost g = 0 := by
  rw [runStamped,Query.localCost_bind,stamp_local,Query.localCost]

theorem saved_valid (h : q.LinearBefore F hu ha he x (q.readMarked F hu ha g))
    (y : q.PrincipalRequest F hu ha)
    (hy : .preliminary y ∈ (q.runLinear F hu ha he x).requests (q.readMarked F hu ha g)) :
    q.ProbeGood F hu ha (q.saved F hu ha g) := by
  rw [q.linear_trace] at hy
  rw [LinearBefore,Before,q.linear_trace] at h
  exact h _ (occurs_probe _ _ _ _ _ _ _ _ _ _ y hy) (fun _ e => nomatch e)

end GI.Faithful.Ordinary.Elementary.Task
