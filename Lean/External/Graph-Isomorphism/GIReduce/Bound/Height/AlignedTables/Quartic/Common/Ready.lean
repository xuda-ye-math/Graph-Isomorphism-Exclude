module

public import GITheory.FPT.Classification
public import GITheory.FPT.Local
public import GIReduce.Bound.Height.AlignedTables.Quartic.Common.Actual
public import GIReduce.Bound.Height.AlignedTables.Quartic.Common.Fixed
public import GIReduce.Bound.Height.Joined.Quartic.Packet

@[expose] public section

/-!
# The last projected comparison on a stabilized packet

The proof only assumes the correctness of the recorded packet. The
two restricted subgroups automatically pass both top tests. If the
comparison succeeds, one ordinary merged request suffices to recover
the entire simultaneous intersection.
-/

namespace GI.Faithful.Ordinary.Frame.RowSource

open GI.Height GI.Faithful.Linked

variable {d a : ℕ} {j : Internal d} {F : Frame j} (x : F.RowSource)
    (ord : Simple.ExceptionalOrder.{0} d a)
    (main : GI.CFSG.Factors) (estimates : OuterBudget.EstimatesAt GI.CFSG.Scale.floor)
    (h : x.Contains true) (A B : (x.presented true).Side)
    (ha : x.Aligned true A) (hb : x.Aligned true B)
    {u : Perm (F.markCount true)} (l : A.Ready B u)
    (hl : (x.joinLate main estimates h A B ha hb).Correct l)

include hl

set_option maxHeartbeats 600000 in
theorem ready_exact :
    (x.commonTrial ord main estimates h B hb l.packet.C l.first l.second).Exact
      (l.packet.C.agreeing (x.commonCuts main estimates h B hb l.packet.C) l.first l.second) := by
  let J := x.joinLate main estimates h A B ha hb
  exact x.common_exact ord main estimates h B hb l.packet.C l.first l.second A ha
    l.packet.left l.packet.right l.packet.value.rep.1 l.packet.value.rep.2 hl.first hl.second
    (J.first_cover l.packet.value u l.packet.inside hl.fixed)
    (J.second_cover l.packet.value u l.packet.inside hl.fixed) l.packet.independent
    hl.first_top hl.second_top

end GI.Faithful.Ordinary.Frame.RowSource
