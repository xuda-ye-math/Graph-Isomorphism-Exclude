module

public import GIReduce.Vector.Homogeneous.Quartic.Split.Measured

@[expose] public section

/-!
# Substitution of a probe followed by a dependent split

The denominator probe determines which preliminary addresses may
occur. Correctness of the continuation uses the actual probe result.
The visit and local cost bounds also cover an incorrect probe result.
-/

noncomputable section

namespace GI.Tasks.Branch.Series

open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame

universe n i

variable {d : ℕ} {j : Internal d} {R : Frame j} {C : Rules}
    {B : Branch.{n,i,0}} {x : B.Node}
    {go : B.Calls (fun z : R.Request C => z.val.Reply) x}
    {I α β : Type} {Reply : I → Type} {b m work calls : ℕ} {test : β → Prop}

def probedSplitAction (probe : Fragment go β test True m 0 0 0)
    (S : β → Series go Reply) (q : Query Reply α) (tag : I → Kind)
    (finish : α → B.Reply x) (hk : (B.label x).kind = .vector)
    (hp : (2:ℝ) * m ≤ B.mass x)
    (hs : ∀ a f, (S a).Runs q f)
    (hc : ∀ a f, test a → (∀ z ∈ (S a).trace q f, (S a).good z ((S a).answer f z)) →
      B.Good x (finish (q.run ((S a).answer f))))
    (hw : ∀ a f, q.localCost ((S a).answer f) + (((S a).trace q f).map (S a).work).sum ≤ work)
    (hn : ∀ a f, (((S a).trace q f).map (S a).calls).sum ≤ calls)
    (hm : ∀ a f, (S a).SplitLedger f tag ((S a).trace q f) b) :
    Branch.Action go work calls where
  body := probe.body.bind fun a => (q.substitute (S a).apply).bind fun y => .done (finish y)
  visits f := probe.visits f ++ (S (probe.body.run f)).visits q f
  valid f hf hv := by
    unfold ValidShort at hf
    rw [Query.requests_bind,Query.requests_bind,Query.requests,List.append_nil] at hf
    rw [Query.run_bind,Query.run_bind,Query.run,Query.run_substitute]
    refine hc _ f (probe.valid f True.intro (fun z h => hf z (List.mem_append_left _ h))
      (fun z h => hv z (List.mem_append_left _ h))) ?_
    exact (S _).valid q f (hs _ f) (fun z h => hf z (List.mem_append_right _ h))
      (fun z h => hv z (List.mem_append_right _ h))
  localCost f := by
    let a := probe.body.run f
    rw [Query.localCost_bind,Query.localCost_bind,Query.localCost,add_zero,Query.localCost_substitute,
      List.map_append,List.sum_append]
    have h₁ := probe.localCost f True.intro
    rw [zero_add] at h₁
    have h₂ := (Nat.add_le_add_left ((S a).list_cost f ((S a).trace q f) (hs a f))
      (q.localCost ((S a).answer f))).trans_eq (Nat.add_assoc _ _ _).symm
    have h₃ := h₂.trans (Nat.add_le_add_right (hw a f) _)
    exact (Nat.add_le_add h₁ h₃).trans_eq (Nat.add_left_comm _ _ _)
  requests f := by
    let a := probe.body.run f
    rw [Query.requests_bind,Query.requests_bind,Query.requests,List.append_nil,
      Query.requests_substitute,List.length_append,List.map_append,List.sum_append]
    have h₁ := probe.requests f True.intro
    rw [zero_add] at h₁
    have h₂ := ((S a).list_length f ((S a).trace q f) (hs a f)).trans
      (Nat.add_le_add_right (hn a f) _)
    exact (Nat.add_le_add h₁ h₂).trans_eq (Nat.add_left_comm _ _ _)
  balanced f := (hm _ f).probed (hs _ f) hk probe hp

end GI.Tasks.Branch.Series
