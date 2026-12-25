module

public import GIReduce.Abelian.Preliminary.Quartic.Allowance.Chart

@[expose] public section

/-!
# Extending a preliminary controller to impossible histories

The implementation on a valid history is supplied only with the
proof obtained from its prefix. The extension gives a zero-call
answer at inconsistent histories. The transparency theorem removes
this extension before replaying any valid prefix.
-/

noncomputable section

namespace GI.Abelian.Preliminary.Cover.Chart

open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame GI.Tasks

universe u v

variable {H : Type} {Q I G : Type*} [Group H] [Group Q] [Group G]
    [DecidableEq H] [DecidableEq I] {n : ℕ} (C : Chart H Q I n)
    (r : Request H) (M : Lifts C.top r.left) (q : H →* G) (gate : Prop)
    {d : ℕ} {j : Internal d} {R : Frame j} {c : Rules}
    {B : Branch.{u,v,0}} {x : B.Node}
    (go : B.Calls (fun z : R.Request c => z.val.Reply) x)
    (m work calls : ℕ)

def emptyReply (s : Stage H H H) : s.Reply :=
  match s with
  | .matching _ => none
  | .ordinary _ => none
  | .centers _ => none

def impossibleHistory (h : ¬gate) : C.pairedHandlers r M q gate go m work calls where
  guard _ := True
  piece s := Branch.Fragment.terminal go (.done (emptyReply s))
    (fun _ _ _ hg => False.elim (h hg))
    (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.zero_le _)
  inside _ _ _ := True.intro

variable {C r M q gate go m work calls} {P : Prop}
    (required : gate → P)
    (next : P → C.pairedHandlers r M q gate go m work calls)

open Classical in
def onHistory : C.pairedHandlers r M q gate go m work calls :=
  if h : P then next h
  else C.impossibleHistory r M q gate go m work calls (mt required h)

theorem onHistory_eq (hp : P) : onHistory required next = next hp := by
  rw [onHistory,dite_eq_left hp]

end GI.Abelian.Preliminary.Cover.Chart
