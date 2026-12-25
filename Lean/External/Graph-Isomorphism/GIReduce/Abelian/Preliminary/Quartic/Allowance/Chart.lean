module

public import GITheory.FPT.Ledger
public import GIReduce.Abelian.Preliminary.Quartic.Allowance.Action
public import GIReduce.Abelian.Types.Ordinary.Quartic.Direct

@[expose] public section

/-!
# Paired actions on preliminary charts

A selected matching fragment and a selected ordinary fragment can
certify size conditions on all traces. Correctness is required only
for visited calls with valid replies. The final answer is compressed
in the original chart.
-/

noncomputable section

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

abbrev pairedHandlers :=
  PairedController go (C.transcript r M) (C.gated q gate)
    (GI.CFSG.Scale.ledger * m) (work / 3) (calls / 3)

def pairedStageAction (t : C.pairedHandlers r M q gate go m work calls)
    (spec : gate → Spec r q (C.denotedCenter q) (C.transcript r M))
    (hk : (B.label x).kind = .preliminary) (hm : B.mass x = m)
    (finish : r.Reply → B.Reply x)
    (sound : ∀ a, (gate → r.Good q a ∧ Tables.Compact n a) → B.Good x (finish a)) :
    Branch.Action go work calls := by
  have ha : ((GI.CFSG.Scale.ledger * m : ℕ) : ℝ) ≤ GI.CFSG.Scale.ledger * B.mass x := by
    rw [hm, Nat.cast_mul]
  exact (t.action (base := 0) hk ha (fun a => finish (C.packed a))
    (fun f => (C.schedule C.computed r M f).1) (fun f => (C.schedule C.computed r M f).2.le)
    (fun f hf => sound _ (C.gated_correct r M q gate spec f hf))).widen go
      ((Nat.zero_add _).le.trans (Nat.mul_div_le _ _)) (Nat.mul_div_le _ _)

end GI.Abelian.Preliminary.Cover.Chart
