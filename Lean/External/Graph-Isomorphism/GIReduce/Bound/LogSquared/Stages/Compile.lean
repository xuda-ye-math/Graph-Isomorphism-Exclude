module

public import GIReduce.Abelian.Preliminary.Quartic.Allowance.Ledger
public import GIReduce.Bound.LogSquared.Wide.Action
public import GIReduce.Query.Substitute

@[expose] public section

/-!
# Substitution of mixed fragments in a preliminary script

A guard is checked only on the stages visited by the actual adaptive
script. The guard proof must hold for all raw replies. Correctness of
a fragment is required only when its short queries and the actual
recursive calls are valid.
-/

noncomputable section
set_option autoImplicit false

namespace GI.LogSquared.Wide.Stages

open GI.Abelian.Preliminary
open GI.Tasks GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame

universe n i

variable {d w u : ℕ} {j : Internal d} {R : Frame j} {C : Rules}
    {B : Branch.{n,i,0}} {x : B.Node}
    (go : B.Calls (reply (F := R) (c := C) (w := w) (u := u)) x)
    {H P U α : Type} (p : Query (@Stage.Reply H P U) α)
    (good : ∀ s : Stage H P U, s.Reply → Prop)
    (a work calls : ℕ)

structure Plan where
  guard : Stage H P U → Prop
  piece : ∀ s : Stage H P U, Wide.Fragment go s.Reply (good s) (guard s)
    (s.pairedCharge a) 0 work calls
  inside : ∀ f : Inputs R C w u, ∀ s ∈ p.requests
    (Query.induced (fun i => (piece i).body) f), guard s

namespace Plan

variable {go p good a work calls} (t : Plan go p good a work calls)
    (f : Inputs R C w u)

def service := Query.induced (fun s => (t.piece s).body) f

def body : Dialogue R C w u α := p.substitute fun s => (t.piece s).body

def visits := (p.requests (t.service f)).flatMap (fun s => (t.piece s).visits f)

theorem valid (hf : Checks f t.body)
    (hr : ∀ y ∈ t.visits f, Checks f (go y) → B.Good (B.next x y) ((go y).run f)) :
    ∀ s ∈ p.requests (t.service f), good s (t.service f s) := by
  unfold Checks body at hf
  rw [Query.requests_substitute] at hf
  intro s hs
  exact (t.piece s).valid f (t.inside f s hs)
    (fun y hy => hf y (List.mem_flatMap.mpr ⟨s,hs,hy⟩))
    (fun y hy => hr y (List.mem_flatMap.mpr ⟨s,hs,hy⟩))

private theorem flatten {I J : Type*} (l : List I) (r : I → List J)
    (v : I → ℕ) (c : J → ℕ) {k : ℕ} (hl : l.length ≤ 3)
    (h : ∀ i ∈ l, v i ≤ k + ((r i).map c).sum) :
    (l.map v).sum ≤ 3*k + ((l.flatMap r).map c).sum := by
  refine le_trans (b := l.length * k + ((l.flatMap r).map c).sum) ?_
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ hl) _)
  clear hl
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons,List.sum_cons,List.flatMap_cons,List.map_append,List.sum_append,
      List.length_cons,Nat.succ_mul]
    have head := h i List.mem_cons_self
    have tail := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    omega

theorem work_bound (s : Stage.Schedule (p.requests (t.service f))) :
    t.body.localCost f ≤ p.localCost (t.service f) + 3*work +
      ((t.visits f).map (fun y => (go y).localCost f)).sum := by
  rw [body,Query.localCost_substitute,Nat.add_assoc]
  exact Nat.add_le_add_left (flatten _ _ _ _ s.length
    (fun i hi => (t.piece i).localCost f (t.inside f _ hi))) _

theorem calls_bound (s : Stage.Schedule (p.requests (t.service f))) :
    (t.body.requests f).length ≤ 3*calls +
      ((t.visits f).map (fun y => ((go y).requests f).length)).sum := by
  rw [body,Query.requests_substitute,List.length_flatMap]
  exact flatten _ _ _ _ s.length (fun i hi => (t.piece i).requests f (t.inside f _ hi))

end Plan

end GI.LogSquared.Wide.Stages
