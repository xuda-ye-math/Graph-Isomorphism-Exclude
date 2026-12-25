module

public import GIReduce.Bound.Height.AlignedTables.Quartic.Classes.Preimage

@[expose] public section

/-!
# Simultaneous representatives for compatible kernel values

Choose one main lift for every class label. Equality of main kernels
makes that same lift valid on all linked selected rows. Independent
copies in the joined hull combine the choices into one element.
-/

namespace GI.Faithful.Linked.Presented.Classes

open GI.Height GI.Height.Alignment

variable {G Q : Type} [Group G] [Group Q] [Finite G]
    {d m s k n : ℕ} {x : Presented d m s k n G Q} {Φ : ℝ}
    {S : Schedule x.P Φ} (D : Classes S)

theorem lift_labels (z : Fin k → x.P.top.ker) :
    ∃ w : D.joined.P.read.ker, ∀ i,
      Copies.rows x.P (D.includeKernel w) i = x.P.original.coordinate i (z (D.labels.name i)) := by
  let f : ∀ i, D.joined.P.original.Factor i :=
    fun i => D.joined.P.original.coordinate i (z i)
  obtain ⟨w,hw⟩ := Copies.surjective D.joined.P f
  refine ⟨w,fun i => ?_⟩
  let a := D.labels.name i
  have ha : Copies.rows D.joined.P w a =
      Copies.rows D.joined.P (D.joined.P.prior (z a)) a := by
    exact (congrFun hw a).trans (Copies.prior D.joined.P (z a) a).symm
  rw [← Copies.prior]
  apply (x.P.rows_equal _ _ _).mpr
  intro p hp
  exact (D.joined.P.rows_equal _ _ _).mp ha p (congrArg D.labels.name hp)

theorem matching_rows (y : x.P.read.ker) (hy : y ∈ S.compatible) :
    ∃ w : D.joined.P.read.ker, ∀ i, S.links.Selected i →
      mainMap (S.links.W i) (Copies.rows x.P (D.includeKernel w) i) =
        mainMap (S.links.W i) (Copies.rows x.P y i) := by
  choose z hz using fun i =>
    S.links.main_onto i (mainMap (S.links.W i) (Copies.rows x.P y i))
  obtain ⟨w,hw⟩ := D.lift_labels z
  refine ⟨w,fun i hi => ?_⟩
  rw [hw i]
  change S.links.main i (z (D.labels.name i)) = _
  have he : (S.links.main (D.labels.name i)).ker = (S.links.main i).ker := by
    rcases (D.related _ _).mp (D.labels.related i) with he | ⟨_,he⟩
    · rw [← he]
    exact he
  obtain ⟨u,hi',hj'⟩ := hy i hi _ he.symm
  exact (Links.agree he _ u ((hz _).trans hj'.symm)).trans hi'

end GI.Faithful.Linked.Presented.Classes
