module

public import GIReduce.Bound.Ordinary.Enlarge.Solver.Raised.Immediate

@[expose] public section

/-!
# A visited child is charged to its parent

The usual upper bound for local cost does not imply this property.
A terminal piece has no visits. For a recursive port the child query
is an actual subprogram, and an added local charge can only help.
-/

noncomputable section

namespace GI.Tasks.Branch

open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame

universe n i

variable {d : ℕ} {j : Internal d} {R : Frame j} {C : Rules}
    {B : Branch.{n,i,0}} {x : B.Node}
    {go : B.Calls (fun z : R.Request C => z.val.Reply) x}
    {α : Type} {good : α → Prop} {guard : Prop} {mass eqns work calls : ℕ}

def Fragment.Pays (a : Fragment go α good guard mass eqns work calls)
    (f : R.ShortAnswers C) : Prop :=
  ∀ y ∈ a.visits f, (go y).localCost f ≤ a.body.localCost f

def Action.Pays (a : Action go work calls) (f : R.ShortAnswers C) : Prop :=
  ∀ y ∈ a.visits f, (go y).localCost f ≤ a.body.localCost f

theorem Fragment.Pays.charge {a : Fragment go α good guard mass eqns work calls}
    {f : R.ShortAnswers C} (h : a.Pays f) (fee : ℕ) : (a.charge fee).Pays f := by
  intro y hy
  exact (h y hy).trans (Nat.le_add_left _ _)

theorem Port.fragment_pays (go : B.Calls (fun z : R.Request C => z.val.Reply) x)
    (p : B.Port x α good mass) (guard : Prop) (eqns work calls : ℕ) (f : R.ShortAnswers C) :
    (p.fragment go guard eqns work calls).Pays f := by
  intro y hy
  change y ∈ [p.child] at hy
  rw [List.mem_singleton] at hy
  subst y
  simp only [fragment,Query.localCost_bind,Query.localCost,add_zero,le_refl]

end GI.Tasks.Branch

namespace GI.Faithful.Ordinary.Frame.Raised

open GI.Bound GI.Tasks GI.Faithful.Ordinary.Frame.Stage

universe n i

variable {d a e : ℕ} {j u : Internal d} {R : Frame j} {F : Frame u}
    {p : Monomial} {r : Tables.Rates} {c : Rules}
    {B : Branch.{n,i,0}} {x : B.Node}
    (go : B.Calls (fun z : R.Request c => z.val.Reply) x)
    (h : R.Raised F p e) (U : Grant a p e r c j)
    {v : Internal d} (G : Frame v) (hd : 5 ≤ d)
    (ht : G.topLog ≤ F.topLog)
    (hb : v.measure ≤ (ticketMeasure a).eval (Scales.mk d).P u.measure)

theorem route_pays (port : ¬ G.Reached hd → B.Port x v.Reply v.Good G.taskMass)
    (f : R.ShortAnswers c) : (route go h U G hd ht hb port).Pays f := by
  unfold route
  split
  · exact fun _ hy => (List.not_mem_nil hy).elim
  · rename_i hn
    exact ((port hn).fragment_pays go True 0 0 0 f).charge (G.actualFee hd r.operation 0)

end GI.Faithful.Ordinary.Frame.Raised
