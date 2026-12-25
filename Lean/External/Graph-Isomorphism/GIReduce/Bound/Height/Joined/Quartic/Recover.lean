module

public import GITheory.FPT.Classification
public import GITheory.FPT.Local
public import GIReduce.Bound.Height.Joined.Quartic.Settled
public import GIReduce.Bound.Height.AlignedTables.Quartic.Common.Actual
public import GIReduce.Bound.Height.Meeting.Recovery

@[expose] public section

/-!
# Recovering expanded assignments at a fixed packet

The projected agreement need only be imposed on the first coset.
A simultaneous solution always survives that test. The final ordinary
intersection therefore has exactly the desired preimage, including
when the agreement test has already certified emptiness.
-/

namespace GI.Faithful.Linked.Presented.Side.Join

variable {G Q : Type} [Group G] [Group Q] [Finite G] [Finite Q]
    {d m s k n : ℕ} {x : Presented d m s k n G Q} {A B : x.Side} {Φ : ℝ}
    {J : A.Join B Φ} {u : Perm n} {l : A.Ready B u}

namespace Correct

variable (ok : J.Correct l)

include ok

omit [Finite Q] in
theorem restored {w : Answer l.packet.C.group}
    (hw : values w = l.first.solutions ∩ l.second.solutions) :
    values (A.restorePair B l.packet.value u l.packet.inside w) = J.expanded u := by
  rw [ok.first,ok.second] at hw
  exact J.recover _ _ _ ok.fixed hw

theorem rejected (T : l.packet.C.presented.Cuts)
    (hn : ∅ = l.packet.C.agreeing T l.first l.second) :
    values (none : Answer (A.Product B)) = J.expanded u := by
  have he : values (none : Answer l.packet.C.group) = l.first.solutions ∩ l.second.solutions := by
    change ∅ = _
    symm
    apply Set.eq_empty_of_subset_empty
    intro g hg
    rw [hn]
    exact ⟨hg.1,g,hg.2,T.agree_refl g⟩
  exact ok.restored he

end Correct
end GI.Faithful.Linked.Presented.Side.Join

namespace GI.Faithful.Ordinary.Frame.RowSource

open GI.Height GI.Faithful.Linked

variable {d : ℕ} {j : Internal d} {F : Frame j} (x : F.RowSource)
    (main : GI.CFSG.Factors) (estimates : OuterBudget.EstimatesAt GI.CFSG.Scale.floor)
    (h : x.Contains true) (A B : (x.presented true).Side)
    (ha : x.Aligned true A) (hb : x.Aligned true B)
    {u : Perm (F.markCount true)} (l : A.Ready B u)

theorem final_intersection
    (hl : (x.joinLate main estimates h A B ha hb).Correct l)
    (z : GeneratorCoset l.packet.C.group)
    (hz : z.solutions = l.packet.C.agreeing
      (x.commonCuts main estimates h B hb l.packet.C) l.first l.second) :
    (x.commonCuts main estimates h B hb l.packet.C).mergedSet z l.second =
      l.first.solutions ∩ l.second.solutions := by
  have hc := (x.joinLate main estimates h A B ha hb).second_cover
    l.packet.value u l.packet.inside hl.fixed
  have H := x.common_profile main estimates h B hb l.packet.C l.packet.right hc l.packet.value.rep.2
  refine (H.merged l.first.solutions z l.second ?_ hl.second).trans ?_
  · unfold Presented.Common.agreeing at hz
    rw [hl.second] at hz
    exact hz
  exact congrArg (fun Y => l.first.solutions ∩ Y) hl.second.symm

end GI.Faithful.Ordinary.Frame.RowSource
