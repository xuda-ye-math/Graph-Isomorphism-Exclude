module

public import GIReduce.Abelian.Preliminary.Quartic.GeneralCenters.Controller
public import GIReduce.Bound.Ordinary.Enlarge.Solver.Vector

@[expose] public section

/-!
# Composing a projected table with a conditional ordinary return

The table uses local requests only. All recursive visits come from
the continuation. Costs and the fourth moment are therefore inherited
on every trace, including traces with a wrong projected reply.
-/

noncomputable section

namespace GI.Tasks.Branch

open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Abelian.Preliminary GI.Abelian.Preliminary.GeneralCenters

universe u i

variable {d : ℕ} {j : Internal d} {R : Frame j} {C : Rules}
    {B : Branch.{u,i,0}} {x : B.Node}
    (go : B.Calls (fun z : R.Request C => z.val.Reply) x)

structure After (ready : Prop) (work calls : ℕ) where
  body : R.ShortProgram C (B.Reply x)
  visits : R.ShortAnswers C → List (B.Child x)
  valid : ∀ f, ValidShort f body →
    (∀ y ∈ visits f, ValidShort f (go y) → B.Good (B.next x y) ((go y).run f)) →
    ready → B.Good x (body.run f)
  localCost : ∀ f, body.localCost f ≤ work +
    ((visits f).map (fun y => (go y).localCost f)).sum
  requests : ∀ f, (body.requests f).length ≤ calls +
    ((visits f).map (fun y => ((go y).requests f).length)).sum
  balanced : ∀ f, B.Allowance x (visits f)

namespace After

variable {ready : Prop} {work calls : ℕ}

def stop (a : B.Reply x) (h : ready → B.Good x a) : After go ready work calls where
  body := .done a
  visits _ := []
  valid _ _ _ := h
  localCost _ := Nat.zero_le _
  requests _ := Nat.zero_le _
  balanced _ := B.terminal x

def immediate (a : B.Reply x) (h : B.Good x a) : Action go work calls where
  body := .done a
  visits _ := []
  valid _ _ _ := h
  localCost _ := Nat.zero_le _
  requests _ := Nat.zero_le _
  balanced _ := B.terminal x

variable {H : Type} [Group H] {z : Test H} {n : ℕ}

def finish (t : Conditional go z ready n work calls) (reply : Tables.Answer H → B.Reply x)
    (correct : ready → ∀ a, z.Correct a → B.Good x (reply a)) : After go ready work calls where
  body := t.body.bind (fun a => .done (reply a))
  visits := t.visits
  valid f hf hr h := by
    simp only [ValidShort,Query.requests_bind,Query.requests,List.append_nil] at hf
    rw [Query.run_bind,Query.run]
    exact correct h _ (t.valid f hf hr h)
  localCost f := by
    rw [Query.localCost_bind,Query.localCost,add_zero]
    exact t.localCost f
  requests f := by
    rw [Query.requests_bind,Query.requests,List.append_nil]
    exact t.requests f
  balanced := t.balanced

variable {α : Type} (p : R.ShortProgram C α) (good : α → Prop)
    (correct : ∀ f, ValidShort f p → good (p.run f))
    (cost : ∀ f, p.localCost f ≤ work / 6 ∧ (p.requests f).length ≤ calls / 6)
    (next : ∀ a, After go (good a) (reserve work) (reserve calls))

def bind : Action go work calls where
  body := p.bind (fun a => (next a).body)
  visits f := (next (p.run f)).visits f
  valid f hf hr := by
    rw [Query.run_bind]
    rw [ValidShort,Query.requests_bind,List.forall_mem_append] at hf
    exact (next _).valid f hf.2 hr (correct f hf.1)
  localCost f := by
    rw [Query.localCost_bind]
    apply le_trans (Nat.add_le_add (cost f).1 ((next _).localCost f))
    rw [← Nat.add_assoc]
    exact Nat.add_le_add_right (reserve_le _) _
  requests f := by
    rw [Query.requests_bind,List.length_append]
    apply le_trans (Nat.add_le_add (cost f).2 ((next _).requests f))
    rw [← Nat.add_assoc]
    exact Nat.add_le_add_right (reserve_le _) _
  balanced f := (next _).balanced f

end After

end GI.Tasks.Branch

