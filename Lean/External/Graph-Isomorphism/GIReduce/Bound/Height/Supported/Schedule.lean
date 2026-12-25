module

public import GITheory.FPT.Classification
public import GITheory.FPT.Local
public import GIReduce.Bound.Height.Supported.Available
public import GITheory.Group.Height.Alignment.Expand

@[expose] public section

/-!
# The actual late schedule and its restoration bounds

Each side gets its own selected classes. A child coordinate is the
source row modulo the selected product, with an unchanged source on
an unselected row. Every nontrivial coordinate loses at least 1/64.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame.RowSource

open GI.Height GI.Height.Alignment

variable {d : ℕ} {j : Internal d} {F : Frame j} (x : F.RowSource)
    (main : GI.CFSG.Factors) (estimates : OuterBudget.EstimatesAt GI.CFSG.Scale.floor)
    (h : x.Contains true) (A : (x.presented true).Side) (ha : x.Aligned true A)

def schedule : Schedule A.projection F.taskPotential where
  level := x.cutoff
  stable g r := by
    change x.cutoff r = x.cutoff ((x.topRows true).toPerm g r)
    rw [RightAction.toPerm_apply]
    exact x.cutoff_move r g⁻¹
  budget := x.source_available main estimates h A ha

variable (r : x.Row true)

theorem support_limit :
    let s := x.schedule main estimates h A ha
    mass (s.links.Child r) ≤ mass (x.P true r) :=
  ((x.schedule main estimates h A ha).links.child_mass r).trans
    ((mass.congr (A.identify r)).le.trans (mass.mono _))

theorem support_sum :
    let s := x.schedule main estimates h A ha
    (∑ i, mass (s.links.Child i)) ≤ 20480*F.activeMass true := by
  apply le_trans _ (x.sum_rows true h fun i => x.classified_size main true i h)
  exact Finset.sum_le_sum fun i _ => x.support_limit main estimates h A ha i

theorem support_order :
    let s := x.schedule main estimates h A ha
    Nat.clog 2 (Nat.card (s.links.Child r)) ≤ F.maxLog := by
  apply le_trans _ (x.row_log true r)
  apply Nat.clog_mono_right
  exact (Nat.card_le_card_of_surjective _ (QuotientGroup.mk'_surjective _)).trans
    ((Nat.card_congr (A.identify r).toEquiv).le.trans (A.row r).card_le_card_group)

theorem support_drop :
    let s := x.schedule main estimates h A ha
    Nontrivial (s.links.Child r) → potential (s.links.Child r) + 1/64 ≤ F.taskPotential :=
  (x.schedule main estimates h A ha).child_cost r

theorem support_restore :
    let s := x.schedule main estimates h A ha
    ∀ g ∈ s.expanded,
      QuotientGroup.mk' s.denominator g ∈
        A.projection.lift.range.map (QuotientGroup.mk' s.denominator) ↔
      g ∈ A.projection.lift.range :=
  fun _ hg => (x.schedule main estimates h A ha).restore hg

end GI.Faithful.Ordinary.Frame.RowSource
