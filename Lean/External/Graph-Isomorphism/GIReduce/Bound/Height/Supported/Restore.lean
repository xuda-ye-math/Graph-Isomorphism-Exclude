module

public import GIReduce.Bound.Height.Supported.Request

@[expose] public section

/-!
# Pulling back the restored answer on an expanded side

The denominator need not lie in the original side. Only its
intersection with the expansion has this property. This is why
the first coset must have all its values in the expansion when
proving correctness. Size bounds hold without that restriction.
-/

noncomputable section

namespace GI.Faithful.Linked.Presented.Late

variable {G Q : Type} [Group G] [Group Q] [Finite G] {d m s k n : ℕ}
    {x : Presented d m s k n G Q} {Φ : ℝ}
    (L : x.Late Φ) (z : GeneratorCoset x.P.hull)

theorem pair_eq (hz : z.solutions ⊆ L.schedule.expanded) :
    (MonoidHom.fst _ _) '' pairedSet L.schedule.quotient z.solutions x.old.solutions =
      z.solutions ∩ (x.P.lift.range : Set x.P.hull) := by
  rw [x.old_eq]
  ext g
  constructor
  · rintro ⟨⟨a,b⟩,⟨ha,hb,he⟩,rfl⟩
    exact ⟨ha,(L.schedule.restore (hz ha)).mp ⟨b,hb,he.symm⟩⟩
  rintro ⟨hg,hb⟩
  exact ⟨(g,g),⟨hg,hb,rfl⟩,rfl⟩

def unpair (y : GeneratorCoset x.P.hull) :=
  (Adjust.liftPair L.relations z x.old (RightAction.ofPerm x.permutation)
    (List.finRange (s+n)) y).project (MonoidHom.fst _ _)

theorem unpair_exact (hz : z.solutions ⊆ L.schedule.expanded) (y : GeneratorCoset x.P.hull)
    (hy : y.solutions = (L.saturated z).solutions ∩ (L.saturated x.old).solutions) :
    (L.unpair z y).solutions = z.solutions ∩ (x.P.lift.range : Set x.P.hull) := by
  have hh := Adjust.project_exact L.schedule.quotient L.relations L.kernel_eq z x.old
    (QuotientGroup.mk'_surjective _) y hy
  rw [unpair,GeneratorCoset.project_correct,Adjust.liftPair_exact L.schedule.quotient L.relations
    L.kernel_eq z x.old _ _ (by rw [RightAction.toPerm_ofPerm]; exact x.permutation_injective)
    List.mem_finRange _ hh]
  exact L.pair_eq z hz

theorem unpair_length (y : GeneratorCoset x.P.hull) :
    (L.unpair z y).generators.length ≤
      y.generators.length + z.generators.length + x.lifts.length + 2*L.relations.length +
        2 * (((s+n)+(s+n)) * ((s+n)+(s+n))) := by
  have h := Adjust.liftPair_length L.relations z x.old (RightAction.ofPerm x.permutation)
    (List.finRange (s+n)) (by rw [RightAction.toPerm_ofPerm]; exact x.permutation_injective)
    List.mem_finRange y
  rw [List.length_finRange,Fintype.card_fin] at h
  rw [unpair,GeneratorCoset.project,List.length_map]
  exact h

def restored (r : (L.request z).Reply) : Answer x.P.hull :=
  Tables.shrink x.enlargement ((L.raw z r).map (L.unpair z))

theorem restored_short (r : (L.request z).Reply) : Tables.Compact (s+n) (L.restored z r) :=
  Tables.shrink_compact _ _

theorem restored_exact (hz : z.solutions ⊆ L.schedule.expanded) {r : (L.request z).Reply}
    (hr : (L.request z).Good r) :
    values (L.restored z r) = z.solutions ∩ (x.P.lift.range : Set x.P.hull) := by
  apply (Tables.shrink_exact _ _).trans
  have hh := L.raw_exact z hr
  cases he : L.raw z r with
  | none =>
    rw [he] at hh
    have hp := Adjust.no_pair L.schedule.quotient L.relations L.kernel_eq z x.old
      (QuotientGroup.mk'_surjective _) hh.symm
    rw [← L.pair_eq z hz,hp,Set.image_empty]
    rfl
  | some y =>
    rw [he] at hh
    exact L.unpair_exact z hz y hh

end GI.Faithful.Linked.Presented.Late
