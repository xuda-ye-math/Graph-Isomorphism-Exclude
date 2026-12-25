module

public import GIReduce.Bound.LogSquared.Wide.Adapt

@[expose] public section


/-!
# Recovering an answer after one mixed recursive fragment

The final map can use the retained input data and may charge a
fixed cost for recovery. The same recursive visits and the same
short requests suffice for the transformed answer.
-/

noncomputable section
set_option autoImplicit false

namespace GI.LogSquared.Wide.Fragment

open GI.Tasks

open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame

universe n i

variable {d width cap : ℕ} {j : Internal d} {R : Frame j} {C : Rules}
    {B : Branch.{n,i,0}} {x : B.Node}
    {go : B.Calls (reply (F := R) (c := C) (w := width) (u := cap)) x}
    {α β : Type} {good : α → Prop} {done : β → Prop}
    {guard : Prop} {mass eqns work calls : ℕ}
    (P : Fragment go α good guard mass eqns work calls)

def finish (recover : α → β) (fee : ℕ) (he : ∀ y, good y → done (recover y)) :
    Fragment go β done guard mass eqns (work+fee) calls where
  body := P.body.bind fun y => .charge fee (.done (recover y))
  visits := P.visits
  valid f h hf hr := by
    simp only [Query.run_bind,Query.run]
    unfold Checks at hf
    simp only [Query.requests_bind,Query.requests,List.append_nil] at hf
    exact he _ (P.valid f h hf hr)
  localCost f h := by
    rw [Query.localCost_bind,Query.localCost,Query.localCost,add_zero,add_right_comm work fee]
    exact Nat.add_le_add_right (P.localCost f h) fee
  requests f h := by
    rw [Query.requests_bind,Query.requests,Query.requests,List.append_nil]
    exact P.requests f h
  fourth := P.fourth

end GI.LogSquared.Wide.Fragment
end
