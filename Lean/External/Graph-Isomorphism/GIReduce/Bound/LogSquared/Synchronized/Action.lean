module

public import GIReduce.Bound.LogSquared.Synchronized.Recover

@[expose] public section

/-!
# A charged comparison with a total extension off valid histories
-/
noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.VectorEntry.FullAttachment
open GI.Bound GI.Tasks GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Vector.Homogeneous GI.FiniteAlgebra.Transport
open GI.Abelian.Preliminary Track Focused
variable {d e w u n l t work calls : ℕ} {j : Internal d} {R : Frame j} {c : Rules}
    (a : FullAttachment R e)
open GI.LogSquared.Wide.Synchronized

variable (h : a.gate) (main : GI.CFSG) (hd : 5 ≤ d) (U : Early.Space R c l t n e)
    (T : TablesAt R c l t n work calls) (b fee : ℕ)
    {localWork localCount : ℕ}
    (budget : returnCost j e b + fee + fee ≤ localWork)
    (room : Selected.cost (Early.degree j e) fee work ≤ localWork)
    (one : 1 ≤ localCount)
    (count : Focused.Route.count (Early.degree j e) (Early.degree j e) calls ≤ localCount)
    (go : VectorEntry.At R e hd c l t (.inr a))

def ready : Wide.Action go (fee + (fee + work + 3 * localWork)) (calls + 3 * localCount) :=
  Stages.charge go _ _ fee <|
    After.bind go (a.project h main U T fee) a.projectedGood
      (a.project_correct h main U T fee) (a.project_price h main U T fee)
      (a.next h main hd U T b fee budget room one count go)

open _root_.Classical in
def action : Wide.Action go (fee + (fee + work + 3 * localWork)) (calls + 3 * localCount) :=
  if ok : a.gate then a.ready ok main hd U T b fee budget room one count go
  else VectorEntry.done _ go fee (Nat.le_add_right _ _) (none : a.parent.frame.Raw)
    (fun hg => False.elim (ok hg))

include h in
theorem action_eq :
    a.action main hd U T b fee budget room one count go =
      a.ready h main hd U T b fee budget room one count go := by
  simp only [action,dite_eq_left h]

end GI.LogSquared.Wide.VectorEntry.FullAttachment
end
