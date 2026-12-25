module

public import GITheory.FPT.Ledger
public import GIReduce.Bound.LogSquared.Stages.Compile

@[expose] public section

/-!
# A preliminary node in the structural solver

The action runs the substituted script and then decodes the answer.
Every reached handler satisfies its own price and fourth-power bounds.
The schedule bounds the two ledgers independently.
-/

noncomputable section
set_option autoImplicit false

namespace GI.LogSquared.Wide.Stages.Plan

open GI.Abelian.Preliminary
open GI.Tasks GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame

universe n i

variable {d w u : ℕ} {j : Internal d} {R : Frame j} {C : Rules}
    {B : Branch.{n,i,0}} {x : B.Node}
    {go : B.Calls (reply (F := R) (c := C) (w := w) (u := u)) x}
    {H P U α : Type} {p : Query (@Stage.Reply H P U) α}
    {good : ∀ s : Stage H P U, s.Reply → Prop}
    {a work calls : ℕ} (t : Plan go p good a work calls)
    (hk : (B.label x).kind = .preliminary)
    (ha : (a : ℝ) ≤ GI.CFSG.Scale.ledger * B.mass x)

include hk ha

theorem balanced (f : Inputs R C w u) (s : Stage.Schedule (p.requests (t.service f))) :
    B.Allowance x (t.visits f) := by
  rw [Branch.Allowance,hk,ite_eq_right (by decide)]
  apply s.paired_fourth (fun i => (t.piece i).visits f) _ _ ha
  exact fun i hi => by simpa using (t.piece i).fourth f (t.inside f i hi)

def action {base : ℕ} (finish : α → B.Reply x)
    (hs : ∀ f, Stage.Schedule (p.requests f))
    (hc : ∀ f, p.localCost f ≤ base)
    (sound : ∀ f, (∀ s ∈ p.requests f, good s (f s)) → B.Good x (finish (p.run f))) :
    Wide.Action go (base + 3*work) (3*calls) where
  body := t.body.bind (fun y => .done (finish y))
  visits := t.visits
  valid f hf hr := by
    unfold Checks at hf
    simp only [Query.requests_bind,Query.requests,List.append_nil] at hf
    rw [Query.run_bind,Query.run,body,Query.run_substitute]
    exact sound _ (t.valid f hf hr)
  localCost f := by
    rw [Query.localCost_bind,Query.localCost,add_zero]
    exact (t.work_bound f (hs _)).trans
      (Nat.add_le_add_right (Nat.add_le_add_right (hc _) _) _)
  requests f := by
    rw [Query.requests_bind,Query.requests,List.append_nil]
    exact t.calls_bound f (hs _)
  balanced f := t.balanced hk ha f (hs _)

end GI.LogSquared.Wide.Stages.Plan
