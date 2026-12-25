module

public import GITheory.FPT.Classification
public import GITheory.FPT.Local
public import GIReduce.Bound.Height.AlignedTables.Quartic.Common.Compare

@[expose] public section

/-!
# Displaying the final common trial on late rows

The trial is defined for every pair of generator lists. It rejects if
either projection misses a top generator. Only the correctness proof
uses the stabilized covers and the shifted-coset hypotheses.
-/

namespace GI.Faithful.Ordinary.Frame.RowSource

open Function GI.Height GI.Height.Alignment GI.Faithful.Linked

variable {d a : ℕ} {j : Internal d} {F : Frame j} (x : F.RowSource)
    (ord : Simple.ExceptionalOrder.{0} d a)
    (main : GI.CFSG.Factors) (estimates : OuterBudget.EstimatesAt GI.CFSG.Scale.floor)
    (h : x.Contains true) (B : (x.presented true).Side) (hb : x.Aligned true B)
    (C : (x.presented true).Common)
    (U V : GeneratorCoset C.group)

include ord in
theorem common_displayed
    (hU : Surjective (C.projection.top.comp (listGroup U.generators).subtype))
    (hV : Surjective (C.projection.top.comp (listGroup V.generators).subtype)) :
    (C.comparison (x.commonCuts main estimates h B hb C) U V hU hV).Displayed F a :=
  x.comparison_displayed ord _ _ _ _ _ (by omega) rfl
    ((Nat.clog_mono_right _ C.top_order).trans x.top_order)

noncomputable def commonTrial : Trial F a C.group (F.degree + F.markCount true) :=
  if hu : C.numbered.topTest C.projection.top U.generators = true then
    if hv : C.numbered.topTest C.projection.top V.generators = true then
      C.compare (x.commonCuts main estimates h B hb C) U V
        ((C.numbered.topTest_iff _ _).mp hu) ((C.numbered.topTest_iff _ _).mp hv)
        (x.common_displayed ord main estimates h B hb C U V _ _)
    else .empty
  else .empty

variable (A : (x.presented true).Side) (ha : x.Aligned true A) (hi : C.Inside A)

theorem board_complete
    (z : A.projection.hull) (hu : U.solutions = hi.shifted (x.schedule main estimates h A ha) z)
    (hc : hi.Covers (x.schedule main estimates h A ha)) (hp : C.Independent)
    (hU : Surjective (C.projection.top.comp (listGroup U.generators).subtype)) :
    (C.board (x.commonCuts main estimates h B hb C) U hU).Complete := by
  refine hi.complete (x.schedule main estimates h A ha) z U hu _
    (x.common_detected main estimates h B hb C) ?_ hU hp
  have hl : (x.commonCuts main estimates h B hb C).level =
      (x.schedule main estimates h A ha).level := funext x.lateLevel_eq
  rw [hl]
  exact hi.aligned _ main estimates hc (x.source_height main estimates A)

set_option maxHeartbeats 600000 in
theorem common_exact (hj : C.Inside B) (za : A.projection.hull) (zb : B.projection.hull)
    (hu : U.solutions = hi.shifted (x.schedule main estimates h A ha) za)
    (hv : V.solutions = hj.shifted (x.schedule main estimates h B hb) zb)
    (hca : hi.Covers (x.schedule main estimates h A ha))
    (hcb : hj.Covers (x.schedule main estimates h B hb)) (hp : C.Independent)
    (hU : Surjective (C.projection.top.comp (listGroup U.generators).subtype))
    (hV : Surjective (C.projection.top.comp (listGroup V.generators).subtype)) :
    (x.commonTrial ord main estimates h B hb C U V).Exact
      (C.agreeing (x.commonCuts main estimates h B hb C) U V) := by
  rw [commonTrial,dite_eq_left ((C.numbered.topTest_iff _ _).mpr hU),
    dite_eq_left ((C.numbered.topTest_iff _ _).mpr hV)]
  exact C.compare_exact _ U V hU hV _ (x.common_detected main estimates h B hb C)
    (x.board_complete main estimates h B hb C U A ha hi za hu hca hp hU)
    (x.board_complete main estimates h B hb C V B hb hj zb hv hcb hp hV)

end GI.Faithful.Ordinary.Frame.RowSource
