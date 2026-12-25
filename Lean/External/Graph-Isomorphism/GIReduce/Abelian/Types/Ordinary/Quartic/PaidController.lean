module

public import GIReduce.Abelian.Types.Ordinary.Quartic.Paid
public import GIReduce.Abelian.Preliminary.Quartic.Allowance.Chart

@[expose] public section

/-!
# Charging a visited preliminary stage

Only requests made during substitution contribute child visits.
The two sums are evaluated on exactly the same induced answers.
-/

noncomputable section

namespace GI.Abelian.Preliminary

open GI.Tasks GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame

universe n i

variable {d : ℕ} {j : Internal d} {R : Frame j} {C : Rules}
    {B : Branch.{n,i,0}} {x : B.Node}
    (go : B.Calls (fun z : R.Request C => z.val.Reply) x)
    {H P U α : Type} (p : Query (@Stage.Reply H P U) α)
    (good : ∀ s : Stage H P U, s.Reply → Prop)
    (a work calls : ℕ)

namespace PairedController

variable {go p good a work calls} (t : PairedController go p good a work calls)
    (f : R.ShortAnswers C)

theorem pays_of_mem
    (hp : ∀ s ∈ p.requests (t.service f), (t.piece s).Pays f) :
    ∀ y ∈ t.visits f, (go y).localCost f ≤ t.body.localCost f := by
  intro y hy
  obtain ⟨s,hs,hsy⟩ := List.mem_flatMap.mp hy
  rw [body,Query.localCost_substitute]
  apply le_trans (hp s hs y hsy)
  apply le_trans _ (Nat.le_add_left _ _)
  exact List.le_sum_of_mem (List.mem_map.mpr ⟨s,hs,rfl⟩)

theorem pays (hp : ∀ s, (t.piece s).Pays f) :
    ∀ y ∈ t.visits f, (go y).localCost f ≤ t.body.localCost f :=
  t.pays_of_mem f (fun s _ => hp s)

end PairedController

end GI.Abelian.Preliminary

namespace GI.Abelian.Preliminary.Cover.Chart

open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.FiniteAlgebra.Transport GI.Tasks

universe u v

variable {H : Type} {Q I G : Type*} [Group H] [Group Q] [Group G]
    [DecidableEq H] {n : ℕ} (C : Chart H Q I n)
    (r : Request H) (M : Lifts C.top r.left) (q : H →* G) (gate : Prop)
    [DecidableEq I]
    {d : ℕ} {j : Internal d} {R : Frame j} {c : Rules}
    {B : Branch.{u,v,0}} {x : B.Node}
    (go : B.Calls (fun z : R.Request c => z.val.Reply) x)
    (m work calls : ℕ)

theorem pairedStageAction_pays (t : C.pairedHandlers r M q gate go m work calls)
    (spec : gate → Spec r q (C.denotedCenter q) (C.transcript r M))
    (hk : (B.label x).kind = .preliminary) (hm : B.mass x = m)
    (finish : r.Reply → B.Reply x)
    (sound : ∀ a, (gate → r.Good q a ∧ Tables.Compact n a) → B.Good x (finish a))
    (f : R.ShortAnswers c) (hp : ∀ s, (t.piece s).Pays f) :
    (C.pairedStageAction r M q gate go m work calls t spec hk hm finish sound).Pays f := by
  intro y hy
  simp only [pairedStageAction,Branch.Action.widen,PairedController.action,Query.localCost_bind,
    Query.localCost,add_zero]
  exact t.pays f hp y hy

end GI.Abelian.Preliminary.Cover.Chart
