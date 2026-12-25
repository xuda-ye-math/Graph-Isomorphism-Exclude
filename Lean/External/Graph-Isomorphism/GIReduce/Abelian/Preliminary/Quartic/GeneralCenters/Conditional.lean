module

public import GIReduce.Abelian.Preliminary.Quartic.Allowance.Action
public import GIReduce.Abelian.Types.Ordinary.Quartic.Direct

@[expose] public section

/-!
# A conditional action after an independent top projection

The gate is needed for correctness only. Compactness, costs and the
fourth-power bound hold on every transcript, including a failed probe.
-/

namespace GI.Abelian.Preliminary.GeneralCenters

open GI.Tasks GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame

universe u i

variable {d : ℕ} {j : Internal d} {R : Frame j} {c : Rules}
    {B : Branch.{u,i,0}} {x : B.Node}
    (go : B.Calls (fun z : R.Request c => z.val.Reply) x)
    {H : Type} [Group H]

structure Conditional (z : Test H) (gate : Prop) (n work calls : ℕ) where
  body : R.ShortProgram c (Tables.Answer H)
  visits : R.ShortAnswers c → List (B.Child x)
  valid : ∀ f, ValidShort f body →
    (∀ y ∈ visits f, ValidShort f (go y) → B.Good (B.next x y) ((go y).run f)) →
    gate → z.Correct (body.run f)
  compact : ∀ f, Tables.Compact n (body.run f)
  localCost : ∀ f, body.localCost f ≤ work + ((visits f).map (fun y => (go y).localCost f)).sum
  requests : ∀ f, (body.requests f).length ≤ calls +
    ((visits f).map (fun y => ((go y).requests f).length)).sum
  balanced : ∀ f, B.Allowance x (visits f)

end GI.Abelian.Preliminary.GeneralCenters
