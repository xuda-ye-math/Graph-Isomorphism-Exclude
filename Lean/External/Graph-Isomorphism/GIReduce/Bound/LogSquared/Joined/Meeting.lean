module

public import GIReduce.Bound.LogSquared.Joined.Bind
public import GIReduce.Bound.LogSquared.Joined.Settle
public import GIReduce.Bound.Height.Joined.Quartic.Finish

@[expose] public section

/-!
# Recovering the original coset after the last projected comparison

The ordinary child is needed only for a nonempty answer. Its parent
remains the address before the creation of any temporary duplicate.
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
    (l : A.Ready B z)

def restoreAccepted (out : Answer l.packet.C.group) :
    Fragment go (Answer (A.Product B))
      (fun r => x.accepted main.factors main.outer_estimates h A B ha hb l out →
        (x.joinLate main.factors main.outer_estimates h A B ha hb).Correct l →
        values r = (x.joinLate main.factors main.outer_estimates h A B ha hb).expanded z)
      True (20480*F.activeMass true) 0 (returnCost j e b + fee + fee) 1 := by
  cases out with
  | none =>
    exact Fragment.locallyDone go none (fun hz hl =>
      hl.rejected (x.commonCuts main.factors main.outer_estimates h B hb l.packet.C) (hz hl))
  | some out =>
    let g := Track.meeting go main U.reserve hd he entry fee b x h l.packet.C
      (x.commonCuts main.factors main.outer_estimates h B hb l.packet.C) out l.second
      (x.common_cheap main.factors main.outer_estimates h B hb l.packet.C l.packet.right)
    exact g.finish (A.restorePair B l.packet.value z l.packet.inside) fee
      (fun _ hr hz hl => hl.restored (hr.trans
        (x.final_intersection main.factors main.outer_estimates h A B ha hb l hl out (hz hl))))

def finalCall :
    Fragment go (Answer (A.Product B))
      (fun r => (x.joinLate main.factors main.outer_estimates h A B ha hb).Correct l →
        values r = (x.joinLate main.factors main.outer_estimates h A B ha hb).expanded z)
      True (20480*F.activeMass true) 0
      (fee + (effort j e fee work + (returnCost j e b + fee + fee))) (count j e calls + 1) :=
  let trial := x.commonTrial ord main.factors main.outer_estimates h B hb l.packet.C l.first l.second
  let size := common main y entry x ord h B hb l.packet.C l.first l.second
  let T := check main y entry U P fee trial size
  (Fragment.afterLocal go T.body
    (x.accepted main.factors main.outer_estimates h A B ha hb l)
    (fun f hf hl => check_exact main y entry U P fee trial size
      (x.ready_exact ord main.factors main.outer_estimates h A B ha hb l hl) f hf)
    T.price (restoreAccepted main y entry x h A B ha hb U fee go hd he b l)).charge fee

end GI.LogSquared.Wide.Joined
end
