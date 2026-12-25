module

public import GITheory.FPT.Classification
public import GITheory.FPT.Local
public import Isomorphism.First.Quartic.Ordinary.Provenance.Meeting
public import GIReduce.Bound.Height.Joined.Quartic.Supplier

@[expose] public section

/-!
# Propagating a port invariant through the joined comparison

The first test builds a ready packet. The second chooses a coset.
A missing packet or a missing coset stops with no child. Otherwise
the meeting is the only source of a recursive address.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame

open GI.Simple GI.Height GI.Tasks GI.Bound GI.Faithful.Linked

universe n i

variable {d a e : ℕ} {j v w : Internal d} {F : Frame v} {R : Frame j} {H : Frame w}
    {p : Monomial} {r : Tables.Rates} {c : Rules}
    {D : Branch.{n,i,0}} {y : D.Node} {I : D.Child y → Prop}

namespace RowSource

variable (go : D.Calls (fun q : R.Request c => q.val.Reply) y)
    (x : F.RowSource) (ord : ExceptionalOrder.{0} d a)
    (main : GI.CFSG.Factors) (estimates : OuterBudget.EstimatesAt GI.CFSG.Scale.floor)
    (h : x.Contains true) (A B : (x.presented true).Side)
    (ha : x.Aligned true A) (hb : x.Aligned true B)
    {u : Perm (F.markCount true)}
    (entry : H.Entry F) (scope : R.Raised F p e)
    (grant : Raised.Grant a p e r c j) (hd : 5 ≤ d) (send : H.Sends D y a)
    (T : Tables.Reduction r d) (ht : T.Correct) (hp : T.Priced) (fee : ℕ)
    (f : R.ShortAnswers c) (valid : send.Preserves I)

include valid

theorem restore_honors (l : A.Ready B u) (z : Answer l.packet.C.group) :
    (x.restoreAccepted go ord main estimates h A B ha hb entry scope grant hd send fee l z).Honors f I := by
  cases z with
  | none => exact fun _ hy => (List.not_mem_nil hy).elim
  | some z =>
    unfold restoreAccepted
    apply Branch.Fragment.Honors.finish
    apply aligned_call_honors
    exact valid

theorem final_honors (l : A.Ready B u) :
    (x.finalCall go ord main estimates h A B ha hb entry scope grant hd send T ht hp fee l).Honors f I := by
  unfold finalCall
  apply Branch.Fragment.Honors.charge
  apply Branch.Fragment.honors_afterLocal
  exact x.restore_honors go ord main estimates h A B ha hb entry scope grant hd send fee f valid l _

theorem settled_honors (z : Option (A.Ready B u)) :
    (x.afterSettled go ord main estimates h A B ha hb entry scope grant hd send T ht hp fee z).Honors f I := by
  cases z with
  | none => exact fun _ hy => (List.not_mem_nil hy).elim
  | some l =>
    exact x.final_honors go ord main estimates h A B ha hb entry scope grant hd send T ht hp fee f valid l

theorem joined_honors (u : Perm (F.markCount true)) :
    (x.joinedComparison go ord main estimates h A B ha hb entry scope grant hd send T ht hp fee u).Honors f I := by
  unfold joinedComparison
  apply Branch.Fragment.honors_afterLocal
  exact x.settled_honors go ord main estimates h A B ha hb entry scope grant hd send T ht hp fee f valid _

end RowSource

theorem Stage.expanded_honors (go : D.Calls (fun q : R.Request c => q.val.Reply) y)
    (s : F.Stage true) (z : GeneratorCoset (v.cover.group × v.cover.group))
    (ord : ExceptionalOrder.{0} d a)
    (main : GI.CFSG.Factors) (estimates : OuterBudget.EstimatesAt GI.CFSG.Scale.floor)
    (entry : H.Entry F) (scope : R.Raised F p e)
    (grant : Raised.Grant a p e r c j) (hd : 5 ≤ d) (send : H.Sends D y a)
    (T : Tables.Reduction r d) (ht : T.Correct) (hp : T.Priced) (fee : ℕ)
    (f : R.ShortAnswers c) (valid : send.Preserves I) :
    (s.solveExpanded go z ord main estimates entry scope grant hd send T ht hp fee).Honors f I :=
  (s.source z).joined_honors go ord main estimates (s.contains z)
    (s.left z) (s.right z) (s.left_aligned z) (s.right_aligned z)
    entry scope grant hd send T ht hp fee f valid (s.twist z)

namespace Quartic

variable {k : ℕ} {hd : 5 ≤ d} {t : Raised.Plan}

theorem comparison_honors (go : D.Calls (fun q : R.Request t.rules => q.val.Reply) y)
    (S : Core t hd k) (available : Raised.Late.Available t (lateTable t) j)
    (send : H.Sends D y t.a) (he : F.Exact) (entry : H.Entry F)
    (scope : R.Raised F (Raised.Late.domain t) t.depth)
    (z : GeneratorCoset (v.cover.group × v.cover.group)) (f : R.ShortAnswers t.rules)
    (valid : send.Preserves I) :
    (comparison go S available send F he entry scope z).Honors f I := by
  unfold comparison
  apply Branch.Fragment.Honors.price
  exact (F.lateStage he).expanded_honors go z S.order S.models S.estimates entry scope
    available.permit hd send S.tables S.correct S.priced _ f valid

end Quartic
end GI.Faithful.Ordinary.Frame
