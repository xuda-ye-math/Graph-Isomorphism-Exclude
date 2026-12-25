module

public import GITheory.FPT.Classification
public import GITheory.FPT.Local
public import GIReduce.Bound.Height.Joined.Quartic.Filter

@[expose] public section

/-!
# A single table query for one translated side

Read a candidate on the common action and a witness on the
class cover. Only the first component is needed after the test.
The output map may translate the result back to a paired coset.
-/

namespace GI.Faithful.Linked.Presented.Common.Inside

open GI.Height.Alignment GI.Faithful.Ordinary

variable {G Q Y : Type} [Group G] [Group Q] [Group Y] [Finite G] [DecidableEq G]
    {d m s k n a t : ℕ}
    {x : Presented d m s k n G Q} {A : x.Side} {C : x.Common}
    (h : C.Inside A) {Φ : ℝ} {S : Schedule A.projection Φ}
    (D : Classes (x := A.presented) S) (z : A.projection.hull)
    {j : Internal d} {F : Frame j}
    (shown : (h.pairedFilter D).Displayed F a)
    (M : Numbered d t Y) (π : C.group →* Y) (b : Y)

noncomputable def trial : Trial F a Y t :=
  let P := h.filterLeft D
  let R := filterRight (C := C) D
  P.trial R C.host (D.preimage_numbered C.Top C.numbered) C.numbered shown
    (D.cuts.panel.action z) (D.panel.action (classShift D z)) M (π.comp (P.left R)) b

theorem trial_exact (hc : C.Independent) :
    (h.trial D z shown M π b).Exact ((fun g => π g * b) '' h.shifted S z) := by
  let P := h.filterLeft D
  let R := filterRight (C := C) D
  rw [← h.filter_exact D z,Set.image_image]
  exact P.trial_exact R C.host (D.preimage_numbered C.Top C.numbered) C.numbered shown
    (D.cuts.panel.action z) (D.panel.action (classShift D z)) M (π.comp (P.left R)) b
    (h.restricted_complete D.cuts hc) (D.preimage_complete C.Top)
    (D.cuts.panel.unused z) (D.panel.unused (classShift D z))

end GI.Faithful.Linked.Presented.Common.Inside

namespace GI.Faithful.Ordinary.Frame.RowSource

open GI.Height GI.Faithful.Linked

variable {d a : ℕ} {j : Internal d} {F : Frame j} (x : F.RowSource)
    (ord : Simple.ExceptionalOrder.{0} d a)
    (main : GI.CFSG.Factors) (estimates : OuterBudget.EstimatesAt GI.CFSG.Scale.floor)
    (h : x.Contains true) (A : (x.presented true).Side) (ha : x.Aligned true A)
    {C : (x.presented true).Common} (hi : C.Inside A)

include ord in
theorem filter_displayed :
    (hi.pairedFilter (x.classes main estimates h A ha)).Displayed F a := by
  let D := x.classes main estimates h A ha
  exact x.comparison_displayed ord (hi.filterLeft D)
    (Presented.Common.Inside.filterRight (C := C) D)
    C.host (D.preimage_numbered C.Top C.numbered) C.numbered (by omega) rfl
    ((Nat.clog_mono_right 2 C.top_order).trans x.top_order)

end GI.Faithful.Ordinary.Frame.RowSource
