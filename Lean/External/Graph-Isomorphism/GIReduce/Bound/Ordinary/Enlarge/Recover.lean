module

public import GIReduce.Bound.Ordinary.Enlarge.Request
public import GIReduce.Table.One.Pair

@[expose] public section

/-!
# Restoring membership in the old subgroup

Lift each successful quotient answer to correlated pairs. Since
the denominator lies in the old image, the first projection of
these pairs is exactly the requested intersection. The final
compression also bounds the list on malformed answer traces.
-/

namespace GI.Faithful.Linked.Presented

variable {G Q : Type} [Group G] [Group Q] {d m s k n : ℕ} (x : Presented d m s k n G Q)
    (z : GeneratorCoset x.P.hull)

theorem pair_eq :
    (MonoidHom.fst _ _) '' pairedSet x.P.quotient z.solutions x.old.solutions =
      z.solutions ∩ (x.P.lift.range : Set x.P.hull) := by
  rw [x.old_eq]
  ext g
  constructor
  · rintro ⟨⟨a,b⟩,⟨ha,hb,he⟩,rfl⟩
    have hh : a*b⁻¹ ∈ x.P.denominator := by
      rw [← x.P.quotient_eq,map_mul,map_inv,he,mul_inv_cancel]
    exact ⟨ha,by
      have hu := x.P.lift.range.mul_mem (x.P.denominator_le_original hh) hb
      rwa [inv_mul_cancel_right] at hu⟩
  rintro ⟨hg,hb⟩
  exact ⟨(g,g),⟨hg,hb,rfl⟩,rfl⟩

def unpair (y : GeneratorCoset x.P.hull) :=
  (Adjust.liftPair x.relations z x.old (RightAction.ofPerm x.permutation)
    (List.finRange (s+n)) y).project (MonoidHom.fst _ _)

theorem unpair_exact (y : GeneratorCoset x.P.hull)
    (hy : y.solutions = (x.saturated z).solutions ∩ (x.saturated x.old).solutions) :
    (x.unpair z y).solutions = z.solutions ∩ (x.P.lift.range : Set x.P.hull) := by
  have hh := Adjust.project_exact x.P.quotient x.relations x.kernel_eq z x.old
    (QuotientGroup.mk'_surjective _) y hy
  rw [unpair,GeneratorCoset.project_correct,Adjust.liftPair_exact x.P.quotient x.relations
    x.kernel_eq z x.old _ _ (by rw [RightAction.toPerm_ofPerm]; exact x.permutation_injective)
    List.mem_finRange _ hh]
  exact x.pair_eq z

theorem unpair_length (y : GeneratorCoset x.P.hull) :
    (x.unpair z y).generators.length ≤
      y.generators.length + z.generators.length + x.lifts.length + 2*x.relations.length +
        2 * (((s+n)+(s+n)) * ((s+n)+(s+n))) := by
  have h := Adjust.liftPair_length x.relations z x.old (RightAction.ofPerm x.permutation)
    (List.finRange (s+n)) (by rw [RightAction.toPerm_ofPerm]; exact x.permutation_injective)
    List.mem_finRange y
  rw [List.length_finRange,Fintype.card_fin] at h
  rw [unpair,GeneratorCoset.project,List.length_map]
  exact h

def restored (r : (x.request z).Reply) : Answer x.P.hull :=
  Tables.shrink x.enlargement ((x.raw z r).map (x.unpair z))

theorem restored_short (r : (x.request z).Reply) : Tables.Compact (s+n) (x.restored z r) :=
  Tables.shrink_compact _ _

theorem restored_exact {r : (x.request z).Reply} (hr : (x.request z).Good r) :
    values (x.restored z r) = z.solutions ∩ (x.P.lift.range : Set x.P.hull) := by
  apply (Tables.shrink_exact _ _).trans
  have hh := x.raw_exact z hr
  cases he : x.raw z r with
  | none =>
    rw [he] at hh
    have hp := Adjust.no_pair x.P.quotient x.relations x.kernel_eq z x.old
      (QuotientGroup.mk'_surjective _) hh.symm
    rw [← x.pair_eq z,hp,Set.image_empty]
    rfl
  | some y =>
    rw [he] at hh
    exact x.unpair_exact z y hh

end GI.Faithful.Linked.Presented
