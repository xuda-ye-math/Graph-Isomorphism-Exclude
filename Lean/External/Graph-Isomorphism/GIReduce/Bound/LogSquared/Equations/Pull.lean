module

public import GIReduce.Bound.LogSquared.Equations.Quotient

@[expose] public section

/-!
# Pulling back the complete affine answer without adding a child visit
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Equations
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tasks
open GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Mixed
open Track
open scoped IsMulCommutative GI.Faithful.Layer.Slice
universe i
variable {d w u a b k m e work calls : ℕ} {j g : Internal d} {c : Rules}
    {R : Frame j} {F : Frame g} {hd : 5 ≤ d} {y : Track.Ticket R e}
    {X : Tariff.Auxiliary.{i}} (go : Respond R e X c w u (Sum.inl y))
    (q : Affine.Raw.Item F hd)

variable (z : Request q k) (ht : F.Exact) (ho : q.task.topOnly F)

abbrev OnTop (work calls : ℕ) :=
  let t := z.through ht ho
  Fragment go t.frame.Raw t.job.Good (q.Inside (F.partSlice (some false)) F.leftover)
    0 (Nat.clog 2 q.order) work calls

def pull (fee : ℕ) (a : OnTop go q z ht ho work calls) :
    Result go q (fee + work) calls where
  body := .charge fee (a.body.bind (fun v => .done ((z.through ht ho).pull v)))
  visits := a.visits
  valid f hg hf hr := by
    rw [Query.run,Query.run_bind,Query.run]
    apply (z.through ht ho).pull_good
    refine a.valid f hg ?_ hr
    intro x hx
    apply hf
    rw [Query.requests,Query.requests_bind,Query.requests,List.append_nil]
    exact hx
  localCost f hg := by
    rw [Query.localCost,Query.localCost_bind,Query.localCost,Nat.add_zero,Nat.add_assoc]
    exact Nat.add_le_add_left (a.localCost f hg) _
  requests f hg := by
    rw [Query.requests,Query.requests_bind,Query.requests,List.append_nil]
    exact a.requests f hg
  fourth := a.fourth


end GI.LogSquared.Wide.Equations
end
