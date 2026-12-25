module

public import GIReduce.Bound.LogSquared.Stages.Action
public import GIReduce.Abelian.Types.Ordinary.Quartic.Direct

@[expose] public section

/-!
# A common three-stage action for both preliminary covers

The surrounding charge covers both preparation and final compression.
The guard affects correctness only and is not used to select a program.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Stages
open GI.Abelian.Preliminary GI.Abelian.Preliminary.Cover
open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.FiniteAlgebra.Transport GI.Tasks

variable {H : Type} {Q I G : Type*} [Group H] [Group Q] [Group G]
  [DecidableEq H] {n : ℕ} (C : Chart H Q I n)
  (r : Request H) (M : Lifts C.top r.left) (q : H →* G) (gate : Prop)

variable [DecidableEq I]

universe u v

variable {d w l : ℕ} {j : Internal d} {R : Frame j} {c : Rules}
  {B : Branch.{u,v,0}} {x : B.Node}
  (go : B.Calls (reply (F := R) (c := c) (w := w) (u := l)) x) (m work calls : ℕ)

abbrev handlers :=
  Plan go (C.transcript r M) (C.gated q gate)
    (GI.CFSG.Scale.ledger * m) work calls

def stageAction (t : handlers C r M q gate go m work calls)
    (spec : gate → Spec r q (C.denotedCenter q) (C.transcript r M))
    (hk : (B.label x).kind = .preliminary) (hm : B.mass x = m)
    (finish : r.Reply → B.Reply x)
    (sound : ∀ a, (gate → r.Good q a ∧ Tables.Compact n a) → B.Good x (finish a)) :
    Wide.Action go (0 + 3*work) (3*calls) := by
  have ha : ((GI.CFSG.Scale.ledger * m : ℕ) : ℝ) ≤ GI.CFSG.Scale.ledger * B.mass x := by
    rw [hm,Nat.cast_mul]
  exact (t.action (base := 0) hk ha (fun a => finish (C.packed a))
    (fun f => (C.schedule C.computed r M f).1) (fun f => (C.schedule C.computed r M f).2.le)
    (fun f hf => sound _ (C.gated_correct r M q gate spec f hf)))

def charge (fee : ℕ) (t : Wide.Action go work calls) : Wide.Action go (fee+work) calls where
  body := .charge fee t.body
  visits := t.visits
  valid := t.valid
  localCost f := (Nat.add_le_add_left (t.localCost f) fee).trans_eq (Nat.add_assoc _ _ _).symm
  requests := t.requests
  balanced := t.balanced

end GI.LogSquared.Wide.Stages
end
