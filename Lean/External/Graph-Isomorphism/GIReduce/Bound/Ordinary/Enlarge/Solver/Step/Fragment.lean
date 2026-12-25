module

public import GIReduce.Bound.Ordinary.Enlarge.Solver.Step.Active

@[expose] public section

/-!
# Replacing an ordinary pending job by mixed recursive calls

The address of each call belongs to the child family of the
current node. The fourth-power condition is imposed on the real
list of calls, only on the interval certified by the controller.
-/

noncomputable section

namespace GI.Tasks.Branch

open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame

universe n i

variable {d : ℕ} {j : Internal d} {R : Frame j} {C : Rules}
    {B : Branch.{n,i,0}} {x : B.Node}
    (r : B.Calls (fun z : R.Request C => z.val.Reply) x)
    {α : Type} {good : α → Prop} {guard : Prop} {mass eqns work calls : ℕ}


structure Fragment (α : Type) (good : α → Prop) (guard : Prop)
    (mass eqns work calls : ℕ) where
  body : R.ShortProgram C α
  visits : R.ShortAnswers C → List (B.Child x)
  valid : ∀ f, guard → ValidShort f body →
    (∀ q ∈ visits f, ValidShort f (r q) → B.Good (B.next x q) ((r q).run f)) →
    good (body.run f)
  localCost : ∀ f, guard → body.localCost f ≤ work +
    ((visits f).map (fun q => (r q).localCost f)).sum
  requests : ∀ f, guard → (body.requests f).length ≤ calls +
    ((visits f).map (fun q => ((r q).requests f).length)).sum
  fourth : ∀ f, guard → ((visits f).map (fun q => B.mass (B.next x q)^4)).sum ≤
    (mass:ℝ)^4 + 32 * (eqns:ℝ)^4

/-- A direct call uses the child's own answer, without postprocessing. -/
structure Port (B : Branch.{n,i,0}) (x : B.Node)
    (α : Type) (good : α → Prop) (mass : ℕ) where
  child : B.Child x
  result : B.Reply (B.next x child) = α
  sound : ∀ y, B.Good (B.next x child) y → good (cast result y)
  small : B.mass (B.next x child) ≤ mass

def Port.fragment (p : B.Port x α good mass) (guard : Prop) (eqns work calls : ℕ) :
    Fragment r α good guard mass eqns work calls where
  body := (r p.child).bind (fun y => .done (cast p.result y))
  visits _ := [p.child]
  valid f _ hf hr := by
    simp only [Query.run_bind,Query.run]
    unfold ValidShort at hf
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

def Fragment.terminal (t : R.ShortProgram C α)
    (hc : ∀ f, guard → ValidShort f t → good (t.run f))
    (hw : ∀ f, guard → t.localCost f ≤ work)
    (hn : ∀ f, guard → (t.requests f).length ≤ calls) :
    Fragment r α good guard mass eqns work calls where
  body := t
  visits _ := []
  valid f h hf _ := hc f h hf
  localCost f h := hw f h
  requests f h := hn f h
  fourth _ _ := by simp; positivity

end GI.Tasks.Branch
