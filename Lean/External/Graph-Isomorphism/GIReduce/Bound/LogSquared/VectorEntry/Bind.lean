module

public import GIReduce.Bound.LogSquared.VectorEntry.Weight

@[expose] public section

/-!
# The probe fixes the actual table request and uses one fourth-power allowance
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.VectorEntry
open GI.Bound GI.Tasks GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Vector.Homogeneous GI.FiniteAlgebra.Transport
open Track
universe i
variable {d e p u w v l t work calls : ℕ} {j : Internal d} {R : Frame j} {c : Rules}
    {X : Tariff.Auxiliary.{i}} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d}

universe n
variable {B : Branch.{n,i,0}} {x : B.Node}
    {go : B.Calls (reply (F := R) (c := c) (w := l) (u := t)) x}
    {I α β : Type} {Reply : I → Type} {m : ℕ} {test : β → Prop}

def afterProbe (probe : Wide.Fragment go β test True m 0 0 0)
    (S : β → Batch go Reply) (q : Query Reply α)
    (finish : α → B.Reply x) (hk : (B.label x).kind = .vector)
    (hp : (2:ℝ) * m ≤ B.mass x)
    (hc : ∀ a f, test a → (∀ z ∈ (S a).trace q f, (S a).good z ((S a).answer f z)) →
      B.Good x (finish (q.run ((S a).answer f))))
    (hw : ∀ a f, q.localCost ((S a).answer f) ≤ work)
    (hm : ∀ a f, (((S a).visits q f).map (fun y => B.weight (B.next x y))).sum ≤
      2 * B.mass x ^ 4) : Wide.Action go work 0 where
  body := probe.body.bind fun a => (q.substitute (S a).apply).bind fun y => .done (finish y)
  visits f := probe.visits f ++ (S (probe.body.run f)).visits q f
  valid f hf hv := by
    unfold Checks at hf
    rw [Query.requests_bind,Query.requests_bind,Query.requests,List.append_nil] at hf
    rw [Query.run_bind,Query.run_bind,Query.run,Query.run_substitute]
    refine hc _ f (probe.valid f True.intro (fun z h => hf z (List.mem_append_left _ h))
      (fun z h => hv z (List.mem_append_left _ h))) ?_
    exact (S _).valid q f (fun z h => hf z (List.mem_append_right _ h))
      (fun z h => hv z (List.mem_append_right _ h))
  localCost f := by
    let a := probe.body.run f
    rw [Query.localCost_bind,Query.localCost_bind,Query.localCost,add_zero,
      List.map_append,List.sum_append]
    have h := probe.localCost f True.intro
    rw [zero_add] at h
    exact (Nat.add_le_add h (((S a).cost q f).trans (Nat.add_le_add_right (hw a f) _))).trans_eq
      (Nat.add_left_comm _ _ _)
  requests f := by
    rw [Query.requests_bind,Query.requests_bind,Query.requests,List.append_nil,
      List.length_append,List.map_append,List.sum_append,zero_add]
    exact Nat.add_le_add (by simpa using probe.requests f True.intro) ((S _).requests q f)
  balanced f := by
    rw [Branch.Allowance,ite_eq_left hk,List.map_append,List.sum_append]
    exact (add_le_add (probe_weight probe f hp) (hm _ f)).trans_eq (by ring)

end GI.LogSquared.Wide.VectorEntry
end
