module

public import GIReduce.Bound.LogSquared.Joined.Panel
public import GIReduce.Bound.Height.AlignedTables.Quartic.Common.Actual

@[expose] public section

/-!
# All four late comparison sites

The size bound is independent of answer correctness. In particular
the final trial fits even if either top test rejects its input list.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Joined
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Faithful.Linked
open GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Mixed
open Focused Track
variable {d w u N e a t work calls : ℕ} {j v : Internal d} {c : Rules}
    {R : Frame j} {F : Frame v} {G Q : Type} [Group G] [Group Q]

variable (main : GI.CFSG) (y : Track.Ticket R e) (entry : y.frame.Entry F)
    (x : F.RowSource) (ord : Simple.ExceptionalOrder.{0} d a)
    (h : x.Contains true) (A B : (x.presented true).Side)
    (ha : x.Aligned true A) (hb : x.Aligned true B)
    (z : Perm (F.markCount true))

include main entry

theorem initial : Small R e (x.initialTrial ord A B z) :=
  panel main y entry x A.initialPanel B.initialPanel A.presented.enlargement
    B.presented.enlargement (x.presented true).numbered (by omega) rfl

variable {z} (p : A.Packet B z)

theorem first : Small R e (x.firstTrial ord main.factors main.outer_estimates h A B ha p) := by
  let D := x.classes main.factors main.outer_estimates h A ha
  exact panel main y entry x (p.left.filterLeft D)
    (Presented.Common.Inside.filterRight (C := p.C) D)
    p.C.host (D.preimage_numbered p.C.Top p.C.numbered)
    p.C.numbered (by omega) rfl

theorem second : Small R e (x.secondTrial ord main.factors main.outer_estimates h A B hb p) := by
  let D := x.classes main.factors main.outer_estimates h B hb
  exact panel main y entry x (p.right.filterLeft D)
    (Presented.Common.Inside.filterRight (C := p.C) D)
    p.C.host (D.preimage_numbered p.C.Top p.C.numbered)
    p.C.numbered (by omega) rfl

theorem common (C : (x.presented true).Common) (U V : GeneratorCoset C.group) :
    Small R e (x.commonTrial ord main.factors main.outer_estimates h B hb C U V) := by
  unfold RowSource.commonTrial
  split
  · split
    · exact panel main y entry x _ _ (C.subgroupNumbering U)
        (C.subgroupNumbering V) C.numbered (by omega) rfl
    exact True.intro
  exact True.intro

end GI.LogSquared.Wide.Joined
end
