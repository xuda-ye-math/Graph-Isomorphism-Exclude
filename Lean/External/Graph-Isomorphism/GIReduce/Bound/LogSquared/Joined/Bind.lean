module

public import GIReduce.Bound.LogSquared.Wide.Fragment

@[expose] public section

/-!
# Starting a mixed fragment with a bounded comparison

The continuation is run on every possible answer. Only its semantic
postcondition may use the correctness of the initial answer. In
particular a bad answer cannot invalidate the call or mass budgets.
-/

noncomputable section
set_option autoImplicit false

namespace GI.LogSquared.Wide.Fragment

open GI.Tasks GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame

universe n i

variable {d w u : ℕ} {j : Internal d} {R : Frame j} {c : Rules}
    {D : Branch.{n,i,0}} {y : D.Node}
    (go : D.Calls (reply (F := R) (c := c) (w := w) (u := u)) y)
    {α β : Type} {mass firstWork firstCalls work calls : ℕ}
    {done : β → Prop}

def afterLocal (test : Dialogue R c w u α) (good : α → Prop)
    (ok : ∀ f, Checks f test → good (test.run f))
    (bound : ∀ f, test.localCost f ≤ firstWork ∧ (test.requests f).length ≤ firstCalls)
    (next : ∀ v : α, Fragment go β (fun w => good v → done w) True mass 0 work calls) :
    Fragment go β done True mass 0 (firstWork+work) (firstCalls+calls) where
  body := test.bind fun v => (next v).body
  visits f := (next (test.run f)).visits f
  valid f _ h hv := by
    rw [Query.run_bind]
    unfold Checks at h
    rw [Query.requests_bind] at h
    exact (next (test.run f)).valid f True.intro
      (fun z hz => h z (List.mem_append_right _ hz)) hv
      (ok f (fun z hz => h z (List.mem_append_left _ hz)))
  localCost f _ := by
    rw [Query.localCost_bind,add_assoc]
    exact Nat.add_le_add (bound f).1 ((next _).localCost f True.intro)
  requests f _ := by
    rw [Query.requests_bind,List.length_append,add_assoc]
    exact Nat.add_le_add (bound f).2 ((next _).requests f True.intro)
  fourth f _ := (next _).fourth f True.intro

def locallyDone (w : β) (hw : done w) :
    Fragment go β done True mass 0 work calls :=
  terminal go (.done w) (fun _ _ _ => hw)
    (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.zero_le _)

end GI.LogSquared.Wide.Fragment

end
