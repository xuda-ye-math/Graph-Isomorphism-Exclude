module

public import GIReduce.Bound.LogSquared.Synchronized.Plan

@[expose] public section

/-!
# The projected answer guards correctness of the continuation only
-/
noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Synchronized
open GI.Bound GI.Tasks GI.Faithful GI.Faithful.Linked GI.Faithful.Ordinary
  GI.Faithful.Ordinary.Frame
open GI.Abelian GI.Abelian.Preliminary GI.Abelian.Preliminary.Match
open GI.Abelian.Preliminary.Match.Motion GI.FiniteAlgebra.Transport Track Focused
universe v z
universe u i

variable {d : ℕ} {j : Internal d} {R : Frame j} {C : Rules} {l t : ℕ}
    {B : Branch.{u,i,0}} {x : B.Node}
    (go : B.Calls (reply (F := R) (c := C) (w := l) (u := t)) x)

structure After (ready : Prop) (work calls : ℕ) where
  body : Dialogue R C l t (B.Reply x)
  visits : Inputs R C l t → List (B.Child x)
  valid : ∀ f, Checks f body →
    (∀ y ∈ visits f, Checks f (go y) → B.Good (B.next x y) ((go y).run f)) →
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

variable {α : Type} {w m : ℕ} (p : Dialogue R C l t α) (good : α → Prop)
    (correct : ∀ f, Checks f p → good (p.run f))
    (cost : ∀ f, p.localCost f ≤ w ∧ (p.requests f).length ≤ m)
    (next : ∀ a, After go (good a) work calls)

def bind : Wide.Action go (w + work) (m + calls) where
  body := p.bind (fun a => (next a).body)
  visits f := (next (p.run f)).visits f
  valid f hf hr := by
    rw [Query.run_bind]
    rw [Checks,Query.requests_bind,List.forall_mem_append] at hf
    exact (next _).valid f hf.2 hr (correct f hf.1)
  localCost f := by
    rw [Query.localCost_bind]
    apply le_trans (Nat.add_le_add (cost f).1 ((next _).localCost f))
    exact (Nat.add_assoc _ _ _).symm.le
  requests f := by
    rw [Query.requests_bind,List.length_append]
    apply le_trans (Nat.add_le_add (cost f).2 ((next _).requests f))
    exact (Nat.add_assoc _ _ _).symm.le
  balanced f := (next _).balanced f


end After

end GI.LogSquared.Wide.Synchronized
end
