module

public import GITheory.FPT.Ledger
public import GIReduce.Abelian.Preliminary.Controller.Compile

@[expose] public section

/-!
# A preliminary node in the structural solver

The action runs the substituted script and then decodes the answer.
Every reached handler satisfies its own price and fourth-power bounds.
The schedule bounds the two ledgers independently.
-/

noncomputable section

namespace GI.Abelian.Preliminary.Controller

open GI.Tasks GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame

universe n i

variable {d : ℕ} {j : Internal d} {R : Frame j} {C : Rules}
    {B : Branch.{n,i,0}} {x : B.Node}
    {go : B.Calls (fun z : R.Request C => z.val.Reply) x}
    {H P U α : Type} {p : Query (@Stage.Reply H P U) α}
    {good : ∀ s : Stage H P U, s.Reply → Prop}
    {a b work calls : ℕ} (t : Controller go p good a b work calls)
    (hk : (B.label x).kind = .preliminary)
    (ha : (a : ℝ) ≤ GI.CFSG.Scale.ledger * B.mass x) (hb : (b : ℝ) ≤ 2048 * B.mass x)

include hk ha hb

theorem balanced (f : R.ShortAnswers C) (s : Stage.Schedule (p.requests (t.service f))) :
    B.Allowance x (t.visits f) := by
  apply Branch.grouped _ (Stage.ordinaryCharge a) (Stage.equationCharge b)
    B x (fun i => (t.piece i).visits f)
  · rw [hk]
    decide
  · exact fun i hi => (t.piece i).fourth f (t.inside f _ hi)
  · exact (Nat.cast_le.mpr (s.bounds a b).1).trans ha
  exact (Nat.cast_le.mpr (s.bounds a b).2).trans hb

def action {base : ℕ} (finish : α → B.Reply x)
    (hs : ∀ f, Stage.Schedule (p.requests f))
    (hc : ∀ f, p.localCost f ≤ base)
    (sound : ∀ f, (∀ s ∈ p.requests f, good s (f s)) → B.Good x (finish (p.run f))) :
    Branch.Action go (base + 3*work) (3*calls) where
  body := t.body.bind (fun y => .done (finish y))
  visits := t.visits
  valid f hf hr := by
    unfold ValidShort at hf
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
  balanced f := t.balanced hk ha hb f (hs _)

end GI.Abelian.Preliminary.Controller
