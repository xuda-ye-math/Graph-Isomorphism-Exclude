module

public import GIReduce.Bound.Height.Meeting.Columns

@[expose] public section

/-!
# Exact pullback into the first common coset

The ordinary query is on two saturated cosets. First recover the
pairs of original images agreeing modulo the selected residual.
Then pull back the first projection within the first input coset.
This last restriction retains every eligible first representative,
even if the action used for comparison is not faithful.
-/

noncomputable section

namespace GI.Faithful.Linked.Presented.Cuts

open GI.Height GI.Height.Alignment

variable {G Q : Type} [Group G] [Group Q] [Finite G] {d m s k n : ℕ}
    {x : Presented d m s k n G Q} (T : x.Cuts)

theorem pair_eq (A B : GeneratorCoset G) :
    (MonoidHom.fst _ _) '' pairedSet T.quotient (A.project x.P.lift).solutions
      (B.project x.P.lift).solutions = x.P.lift '' T.mergedSet A B := by
  rw [GeneratorCoset.project_correct,GeneratorCoset.project_correct]
  ext v
  constructor
  · rintro ⟨⟨a,b⟩,⟨⟨g,hg,rfl⟩,⟨h,hh,rfl⟩,he⟩,rfl⟩
    exact ⟨g,⟨hg,h,hh,(T.rel_iff g h).mpr he⟩,rfl⟩
  rintro ⟨g,⟨hg,h,hh,he⟩,rfl⟩
  exact ⟨(x.P.lift g,x.P.lift h),⟨⟨g,hg,rfl⟩,⟨h,hh,rfl⟩,(T.rel_iff g h).mp he⟩,rfl⟩

variable [DecidableEq G] (A B : GeneratorCoset G)

def unpair (y : GeneratorCoset x.P.hull) :=
  (Adjust.liftPair T.relations (A.project x.P.lift) (B.project x.P.lift)
    (RightAction.ofPerm x.permutation) (List.finRange (s+n)) y).project (MonoidHom.fst _ _)

theorem unpair_exact (y : GeneratorCoset x.P.hull)
    (hy : y.solutions = (T.saturated A).solutions ∩ (T.saturated B).solutions) :
    (T.unpair A B y).solutions = x.P.lift '' T.mergedSet A B := by
  have hh := Adjust.project_exact T.quotient T.relations T.kernel_eq
    (A.project x.P.lift) (B.project x.P.lift) (QuotientGroup.mk'_surjective _) y hy
  rw [unpair,GeneratorCoset.project_correct,Adjust.liftPair_exact T.quotient T.relations
    T.kernel_eq _ _ _ _ (by rw [RightAction.toPerm_ofPerm]; exact x.permutation_injective)
    List.mem_finRange _ hh]
  exact T.pair_eq A B

def reduced (r : (T.request A B).Reply) : Answer x.P.hull :=
  Tables.shrink x.enlargement ((T.raw A B r).map (T.unpair A B))

theorem reduced_exact {r : (T.request A B).Reply} (hr : (T.request A B).Good r) :
    values (T.reduced A B r) = x.P.lift '' T.mergedSet A B := by
  apply (Tables.shrink_exact _ _).trans
  have hh := T.raw_exact A B hr
  cases he : T.raw A B r with
  | none =>
    rw [he] at hh
    have hp := Adjust.no_pair T.quotient T.relations T.kernel_eq
      (A.project x.P.lift) (B.project x.P.lift) (QuotientGroup.mk'_surjective _) hh.symm
    rw [← T.pair_eq A B,hp,Set.image_empty]
    rfl
  | some y =>
    rw [he] at hh
    exact T.unpair_exact A B y hh

variable {t : ℕ} (R : Numbered d t G)

def merged (r : (T.request A B).Reply) : Answer G :=
  Tables.shrink R ((x.withinCoset R x.P.lift A).pullAnswer A.rep (T.reduced A B r))

theorem merged_short (r : (T.request A B).Reply) : Tables.Compact t (T.merged A B R r) :=
  Tables.shrink_compact _ _

theorem merged_exact {r : (T.request A B).Reply} (hr : (T.request A B).Good r) :
    values (T.merged A B R r) = T.mergedSet A B := by
  apply (Tables.shrink_exact _ _).trans
  have he := T.reduced_exact A B hr
  have hs : values (T.reduced A B r) ⊆ x.P.lift '' A.solutions := by
    rw [he]
    exact Set.image_mono (fun _ h => h.1)
  apply ((x.withinCoset R x.P.lift A).pullAnswer_exact _ _ hs).trans
  change A.solutions ∩ x.P.lift ⁻¹' values (T.reduced A B r) = _
  rw [he]
  ext g
  constructor
  · rintro ⟨hg,a,⟨_,b,hb,h⟩,ha⟩
    refine ⟨hg,b,hb,(T.rel_iff g b).mpr ?_⟩
    rw [← ha]
    exact (T.rel_iff a b).mp h
  exact fun h => ⟨h.1,g,h,rfl⟩

end GI.Faithful.Linked.Presented.Cuts
