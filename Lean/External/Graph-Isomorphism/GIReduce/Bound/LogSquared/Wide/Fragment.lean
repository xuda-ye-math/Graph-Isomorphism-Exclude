module

public import GIReduce.Bound.LogSquared.Wide.TreeCost
public import GIReduce.Bound.Ordinary.Enlarge.Solver.Step.Fragment

@[expose] public section

/-!
# Recursive fragments with the same root packet restrictions

Keep the cost of work apart from the number of packets. Only
the actual sequence of children consumes the fourth-power budget.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tasks
universe i k
variable {d w u a b m : ℕ} {j : Internal d} {c : Rules} {F : Frame j}

open GI.Faithful.Ordinary.Frame GI.Faithful.Linked
variable {B : Branch.{i,k,0}} {x : B.Node}
    (r : B.Calls (reply (F := F) (c := c) (w := w) (u := u)) x)
    {α : Type} {good : α → Prop} {guard : Prop} {mass eqns work calls : ℕ}

abbrev Inputs (F : Frame j) (c : Rules) (w u : ℕ) := ∀ z : Limited F c w u, reply z
abbrev Dialogue (F : Frame j) (c : Rules) (w u : ℕ) :=
  Query (reply (F := F) (c := c) (w := w) (u := u))

def Checks (f : Inputs F c w u) (q : Dialogue F c w u α) : Prop :=
  ∀ z ∈ q.requests f, valid z (f z)

structure Fragment (α : Type) (good : α → Prop) (guard : Prop)
    (mass eqns work calls : ℕ) where
  body : Dialogue F c w u α
  visits : Inputs F c w u → List (B.Child x)
  valid : ∀ f, guard → Checks f body →
    (∀ q ∈ visits f, Checks f (r q) → B.Good (B.next x q) ((r q).run f)) →
    good (body.run f)
  localCost : ∀ f, guard → body.localCost f ≤ work +
    ((visits f).map (fun q => (r q).localCost f)).sum
  requests : ∀ f, guard → (body.requests f).length ≤ calls +
    ((visits f).map (fun q => ((r q).requests f).length)).sum
  fourth : ∀ f, guard → ((visits f).map (fun q => B.mass (B.next x q)^4)).sum ≤
    (mass:ℝ)^4 + 32 * (eqns:ℝ)^4

def direct (p : B.Port x α good mass) (guard : Prop) (eqns work calls : ℕ) :
    Fragment r α good guard mass eqns work calls where
  body := (r p.child).bind (fun y => .done (cast p.result y))
  visits _ := [p.child]
  valid f _ hf hr := by
    simp only [Query.run_bind,Query.run]
    unfold Checks at hf
    simp only [Query.requests_bind,Query.requests,List.append_nil] at hf
    exact p.sound _ (hr _ List.mem_cons_self hf)
  localCost _ _ := by
    rw [Query.localCost_bind,Query.localCost,add_zero]
    exact Nat.le_add_left _ _
  requests _ _ := by
    rw [Query.requests_bind,Query.requests,List.append_nil]
    exact Nat.le_add_left _ _
  fourth _ _ := by
    rw [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    exact le_add_of_le_of_nonneg (pow_le_pow_left₀
      (zero_le_one.trans (B.positive _)) p.small _) (by positivity)

def Fragment.terminal (t : Dialogue F c w u α)
    (hc : ∀ f, guard → Checks f t → good (t.run f))
    (hw : ∀ f, guard → t.localCost f ≤ work)
    (hn : ∀ f, guard → (t.requests f).length ≤ calls) :
    Fragment r α good guard mass eqns work calls where
  body := t
  visits _ := []
  valid f h hf _ := hc f h hf
  localCost f h := hw f h
  requests f h := hn f h
  fourth _ _ := by simp; positivity

end GI.LogSquared.Wide
end
