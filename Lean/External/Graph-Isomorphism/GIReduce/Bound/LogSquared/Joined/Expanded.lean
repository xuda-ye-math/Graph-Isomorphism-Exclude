module

public import GIReduce.Bound.LogSquared.Joined.Meeting
public import GIReduce.Bound.Height.Joined.Quartic.Expanded

@[expose] public section

/-!
# A bounded late comparison under the original root

Every run stabilizes or rejects within the same rank allowance.
The last test adds at most one restoration. The rest of the late
stage uses the two tickets already covered by the recovery bound.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Joined
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Faithful.Linked
open GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Mixed
open Focused Track
variable {d w u N e a t work calls : ℕ} {j v : Internal d} {c : Rules}
    {R : Frame j} {F : Frame v} {G Q : Type} [Group G] [Group Q]

open GI.Tasks
universe i
variable (main : GI.CFSG) (y : Track.Ticket R e) (entry : y.frame.Entry F)
    (x : F.RowSource) (ord : Simple.ExceptionalOrder.{0} d a)
    (h : x.Contains true) (A B : (x.presented true).Side)
    (ha : x.Aligned true A) (hb : x.Aligned true B)
    (U : Early.Space R c w u N e) (P : TablesAt R c w u N work calls)
    (fee : ℕ) {z : Perm (F.markCount true)}
    {X : Tariff.Auxiliary.{i}} (go : Respond R e X c w u (Sum.inl y))
    (hd : 5 ≤ d) (he : 0 < e) (b : ℕ)

def afterSettled (out : Option (A.Ready B z)) :
    Fragment go (Answer (A.Product B))
      (fun r => (x.joinLate main.factors main.outer_estimates h A B ha hb).Concludes out →
        values r = (x.joinLate main.factors main.outer_estimates h A B ha hb).expanded z)
      True (20480*F.activeMass true) 0
      (fee + (effort j e fee work + (returnCost j e b + fee + fee))) (count j e calls + 1) := by
  cases out with
  | none =>
    exact Fragment.locallyDone go none
      (fun h0 => Eq.symm (show (x.joinLate main.factors main.outer_estimates h A B ha hb).expanded z = ∅ from h0))
  | some l => exact finalCall main y entry x ord h A B ha hb U P fee go hd he b l

def compare (z : Perm (F.markCount true)) :
    Fragment go (Answer (A.Product B))
      (fun r => values r = (x.joinLate main.factors main.outer_estimates h A B ha hb).expanded z)
      True (20480*F.activeMass true) 0
      (RowSource.joinedWork (Iteration.count F.degree (F.markCount true))
        (effort j e fee work) (returnCost j e b) fee)
      (RowSource.joinedCalls (Iteration.count F.degree (F.markCount true)) (count j e calls)) :=
  Fragment.afterLocal go (settle main y entry x ord h A B ha hb U P fee z)
    (x.joinLate main.factors main.outer_estimates h A B ha hb).Concludes
    (settle_exact main y entry x ord h A B ha hb U P fee z)
    (settle_price main y entry x ord h A B ha hb U P fee z)
    (afterSettled main y entry x ord h A B ha hb U P fee go hd he b)

def expanded (s : F.Stage true) (z : GeneratorCoset (v.cover.group × v.cover.group)) :
    Track.Expanded go s z (s.joined z main.factors main.outer_estimates)
      (RowSource.joinedWork (Iteration.count F.degree (F.markCount true))
        (effort j e fee work) (returnCost j e b) fee)
      (RowSource.joinedCalls (Iteration.count F.degree (F.markCount true)) (count j e calls)) :=
  compare main y entry (s.source z) ord (s.contains z) (s.left z) (s.right z)
    (s.left_aligned z) (s.right_aligned z) U P fee go hd he b (s.twist z)

end GI.LogSquared.Wide.Joined
end
