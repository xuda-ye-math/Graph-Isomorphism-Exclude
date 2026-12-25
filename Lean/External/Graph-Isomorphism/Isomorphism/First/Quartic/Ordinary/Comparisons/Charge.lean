module

public import GIReduce.Bound.Ordinary.Enlarge.Solver.Raised.Ledger
public import GIReduce.Bound.Height.Joined.Chain

@[expose] public section

/-!
# Lower bounds for the work of the queried subroutines

An initial comparison and its restoration calls can be charged to the
same measured parent query. No validity assumption on their answers
is needed.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.Comparison

open GI.Bound GI.Tasks GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame


universe n i

variable {B : Branch.{n,i,0}} {x : B.Node}
    {d : ℕ} {u v : Internal d} {R : Frame u} {F : Frame v}
    {c : Rules} {go : B.Calls (fun z : R.Request c => z.val.Reply) x}
    {mass work calls m r : ℕ} {b : Bool} {s : F.Stage b}
    {w : GeneratorCoset (v.cover.group × v.cover.group)}

theorem Early.budget (P : Raised.Comparison s w R c work calls)
    (L : ∀ q : s.Ticket w, Raised.Request go s w m r q)
    (fee : ℕ) (f : R.ShortAnswers c) :
    P.body.localCost f + ((P.log L fee f).map (fun q => (L q).body.localCost f)).sum ≤
      (P.program L fee).localCost f := by
  simp only [Raised.Comparison.program,Query.localCost,Query.localCost_bind,
    Query.localCost_substitute,Nat.add_zero]
  change _ ≤ fee + (P.body.localCost f + (((P.attempt fee f).localCost
    (fun q => (L q).body.run f) + ((P.log L fee f).map
      (fun q => (L q).body.localCost f)).sum) + fee))
  omega

theorem Late.budget {α β : Type} {I : Type*} {Ans : I → Type}
    {good : α → Prop} {valid : ∀ j, Ans j → Prop}
    (P : Branch.Fragment go α good True mass 0 work calls)
    (tail : α → Query Ans β)
    (L : ∀ j, Branch.Fragment go (Ans j) (valid j) True mass 0 m r)
    (f : R.ShortAnswers c) :
    P.body.localCost f + ((P.chainLog tail L f).map (fun q => (L q).body.localCost f)).sum ≤
      (P.continueWith tail L).localCost f := by
  rw [Branch.Fragment.continueWith,Query.localCost_bind,Query.localCost_substitute]
  exact Nat.add_le_add_left (Nat.le_add_left _ _) _

end GI.Quartic.OrdinaryRAM.Regular.Comparison
