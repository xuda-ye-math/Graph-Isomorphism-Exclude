module

public import GITheory.FPT.Classification
public import GITheory.FPT.Local
public import GIReduce.Bound.Height.Joined.Quartic.Trial

@[expose] public section

/-!
# The two restrictions on every packet

The comparison is performed in the common coordinates of the stored
coset. Its decoder returns to the paired cover before the rank test.
The two exactness statements apply even when neither expanded side
has any simultaneous solution with the other.
-/

namespace GI.Faithful.Linked.Presented.Side.Join

variable {G Q : Type} [Group G] [Group Q] [Finite G] {d m s k n : ℕ}
    {x : Presented d m s k n G Q} {A B : x.Side} {Φ : ℝ} (J : A.Join B Φ)
    {u : Perm n} (p : A.Packet B u)

theorem first_image :
    A.put B p.value u p.inside '' J.firstShift p.value u p.inside = J.firstSet p.value := by
  rw [← J.first_preimage p.value u p.inside]
  apply Set.image_preimage_eq_of_subset
  rw [A.put_range]
  exact fun _ hv => hv.1

theorem second_image :
    A.put B p.value u p.inside '' J.secondShift p.value = J.secondSet p.value := by
  rw [← J.second_preimage p.value u p.inside]
  apply Set.image_preimage_eq_of_subset
  rw [A.put_range]
  exact fun _ hv => hv.1

end GI.Faithful.Linked.Presented.Side.Join

namespace GI.Faithful.Ordinary.Frame.RowSource

open GI.Height GI.Faithful.Linked

variable {d a : ℕ} {j : Internal d} {F : Frame j} (x : F.RowSource)
    (ord : Simple.ExceptionalOrder.{0} d a)
    (main : GI.CFSG.Factors) (estimates : OuterBudget.EstimatesAt GI.CFSG.Scale.floor)
    (h : x.Contains true) (A B : (x.presented true).Side)
    (ha : x.Aligned true A) (hb : x.Aligned true B)
    {u : Perm (F.markCount true)} (p : A.Packet B u)

noncomputable def joinLate : A.Join B F.taskPotential where
  first := x.lateInput A main estimates h ha
  second := x.lateInput B main estimates h hb

noncomputable def firstTrial : Trial F a (A.Product B)
    ((F.degree + F.markCount true) + (F.degree + F.markCount true)) :=
  p.left.trial (x.classes main estimates h A ha) p.value.rep.1
    (x.filter_displayed ord main estimates h A ha p.left) (A.covers B)
    (A.commonMap B p.value u p.inside) p.value.rep

noncomputable def secondTrial : Trial F a (A.Product B)
    ((F.degree + F.markCount true) + (F.degree + F.markCount true)) :=
  p.right.trial (x.classes main estimates h B hb) p.value.rep.2
    (x.filter_displayed ord main estimates h B hb p.right) (A.covers B)
    (A.commonMap B p.value u p.inside) p.value.rep

theorem firstTrial_exact :
    (x.firstTrial ord main estimates h A B ha p).Exact
      ((x.joinLate main estimates h A B ha hb).firstSet p.value) := by
  rw [← (x.joinLate main estimates h A B ha hb).first_image p]
  exact p.left.trial_exact (x.classes main estimates h A ha) p.value.rep.1
    (x.filter_displayed ord main estimates h A ha p.left) (A.covers B)
    (A.commonMap B p.value u p.inside) p.value.rep p.independent

theorem secondTrial_exact :
    (x.secondTrial ord main estimates h A B hb p).Exact
      ((x.joinLate main estimates h A B ha hb).secondSet p.value) := by
  rw [← (x.joinLate main estimates h A B ha hb).second_image p]
  exact p.right.trial_exact (x.classes main estimates h B hb) p.value.rep.2
    (x.filter_displayed ord main estimates h B hb p.right) (A.covers B)
    (A.commonMap B p.value u p.inside) p.value.rep p.independent

end GI.Faithful.Ordinary.Frame.RowSource
