module

public import GIReduce.Vector.Homogeneous.Quartic.System.Search

@[expose] public section

/-!
# Building a split certificate from ordered labels

The stored projection is an explicit finite sum over the supplied list
of idempotents. A model of the simple kernel module is required only as
a correctness proof. Neither its choice nor any of its coordinates can
affect the output.
-/

namespace GI.Vector.Homogeneous.Split.Labels

open GI.FiniteAlgebra GI.Abelian Module

variable {F G V : Type} [Field F] [Group G] [AddCommGroup V] [Module F V]
    {ρ : LinearRight F G V} {K B : Subgroup G} [B.Normal]
    [DecidableEq (Types.Index ρ B)] [Nontrivial (Types.Index ρ B)]
    (L : Labels ρ B)

def project (i : Fin L.count) : End F V :=
  ∑ a ∈ L.points.toFinset, if L.blocks.label a = i then a.val.val else 0

variable [Finite V] (h : B ≤ K)

theorem project_eq : L.project = (L.blocks.system h).cut := by
  funext i
  change L.project i = L.blocks.cut i
  unfold project Grouping.cut
  apply Finset.sum_congr
  · ext a
    simp [L.covers a]
  intro a _
  by_cases he : L.blocks.label a = i <;> simp [he]

def system : System ρ K (Fin L.count) where
  τ := L.blocks.τ
  cut := L.project
  nonzero := by rw [L.project_eq h]; exact (L.blocks.system h).nonzero
  fixed := by rw [L.project_eq h]; exact (L.blocks.system h).fixed
  orthogonal := by rw [L.project_eq h]; exact (L.blocks.system h).orthogonal
  separate := by rw [L.project_eq h]; exact (L.blocks.system h).separate
  move := by rw [L.project_eq h]; exact (L.blocks.system h).move
  commute := by rw [L.project_eq h]; exact (L.blocks.system h).commute

def construct (hD : Nonempty (Model ρ K)) : Branch ρ K where
  b := L.count
  many := L.many
  system := L.system h
  primitive := hD.elim fun D => (L.branch h D).primitive

omit [Finite V] [B.Normal] [Nontrivial (Types.Index ρ B)] in
theorem length_eq : L.points.length = @Fintype.card _ L.finite := by
  exact (List.toFinset_card_of_nodup L.distinct).symm

include h in
theorem length_le (D : Model ρ K) : L.points.length ≤ finrank F D.U := by
  let _ := L.finite
  let S := (Grouping.individual ρ B).system h
  obtain ⟨a⟩ := (inferInstance : Nonempty (Types.Index ρ B))
  rw [L.length_eq,D.dimension S a]
  exact Nat.le_mul_of_pos_right _ (D.degree_pos S a)

include h in
theorem count_le_rank (D : Model ρ K) : L.count ≤ finrank F D.U :=
  L.count_le.trans (L.length_le h D)

end GI.Vector.Homogeneous.Split.Labels
