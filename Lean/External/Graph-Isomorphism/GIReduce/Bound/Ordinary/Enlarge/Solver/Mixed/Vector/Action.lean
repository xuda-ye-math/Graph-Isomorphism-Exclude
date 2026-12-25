module

public import GIReduce.Bound.Ordinary.Enlarge.Solver.Mixed.Vector.Allowance
public import GIReduce.Bound.Ordinary.Enlarge.Solver.Step.Action

@[expose] public section

/-!
# An executable vector action from a guarded split series

The query substitutes the actual recursive programs. The
unrestricted transcript pays for every repeated request and
for any incomplete split. Correctness uses only answers reached
by this transcript.
-/

noncomputable section

namespace GI.Tasks.Branch.Series

open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame

universe n i

variable {d : ℕ} {j : Internal d} {R : Frame j} {C : Rules}
    {B : Branch.{n,i,0}} {x : B.Node}
    {go : B.Calls (fun z : R.Request C => z.val.Reply) x}
    {I α : Type} {Reply : I → Type}
    (S : Series go Reply) (f : R.ShortAnswers C)

variable (q : Query Reply α) (tag : I → Kind) {b work calls : ℕ}

def splitAction (finish : α → B.Reply x) (hk : (B.label x).kind = .vector)
    (hs : ∀ f, S.Runs q f)
    (hc : ∀ f, (∀ z ∈ S.trace q f, S.good z (S.answer f z)) →
      B.Good x (finish (q.run (S.answer f))))
    (hw : ∀ f, q.localCost (S.answer f) + ((S.trace q f).map S.work).sum ≤ work)
    (hn : ∀ f, ((S.trace q f).map S.calls).sum ≤ calls)
    (hm : ∀ f, S.SplitLedger f tag (S.trace q f) b) :
    Branch.Action go work calls where
  body := (q.substitute S.apply).bind (fun y => .done (finish y))
  visits := S.visits q
  valid f hf hv := by
    unfold ValidShort at hf
    rw [Query.requests_bind,Query.requests,List.append_nil] at hf
    rw [Query.run_bind,Query.run,Query.run_substitute]
    exact hc f (S.valid q f (hs f) hf hv)
  localCost f := by
    rw [Query.localCost_bind,Query.localCost,add_zero,Query.localCost_substitute]
    refine (Nat.add_le_add_left (S.list_cost f (S.trace q f) (hs f)) _).trans ?_
    rw [← Nat.add_assoc]
    exact Nat.add_le_add_right (hw f) _
  requests f := by
    rw [Query.requests_bind,Query.requests,List.append_nil,Query.requests_substitute]
    exact (S.list_length f (S.trace q f) (hs f)).trans (Nat.add_le_add_right (hn f) _)
  balanced f := (hm f).allowance hk (hs f)

end GI.Tasks.Branch.Series
