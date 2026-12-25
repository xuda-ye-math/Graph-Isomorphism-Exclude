module

public import GITheory.LogSquared.Classical.Lines
public import Mathlib.LinearAlgebra.Dimension.Finrank

@[expose] public section

/-!
# Projective families from a spanning set of short orbits

The tensor power need not be irreducible. Select a basis from the
spanning set and close each of its lines under the larger group.
-/

namespace GI.LogSquared.Classical.Natural
open GI.FiniteAlgebra Submodule Module

variable {K G J V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Group G] [Group J] [Finite J] [FiniteDimensional K V]
    (Q : ProjectiveRight K J V) (π : G →* J) (ρ : G →* (V ≃ₗ[K] V))

theorem several (hl : Lifts Q π ρ) {n : ℕ} (S : Set V) (hs : span K S = ⊤)
    (hc : ∀ x ∈ S, Covered (fun g => ρ g x) n) :
    Nonempty (Family Q (finrank K V * (π.range.index * n))) := by
  classical
  obtain ⟨T,ht,hsp,hi⟩ := exists_linearIndependent K S
  let _ := Fintype.ofFinite J
  let b := Basis.mk hi (by rw [Subtype.range_coe,hsp,hs])
  let _ := FiniteDimensional.fintypeBasisIndex b
  let O (x : T) := Finset.univ.image (Q.subspaces.act (K ∙ (x : V)))
  let L := Finset.univ.biUnion O
  have mem (x : T) (j : J) : Q.subspaces.act (K ∙ (x : V)) j ∈ L :=
    Finset.mem_biUnion.mpr ⟨x,Finset.mem_univ _,Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have cases (U : Submodule K V) (hu : U ∈ L) :
      ∃ (x : T) (j : J), Q.subspaces.act (K ∙ (x : V)) j = U := by
    obtain ⟨x,_,hx⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hx
    exact ⟨x,j,hj⟩
  refine ⟨⟨L,?_,?_,?_,?_⟩⟩
  · have bound (x : T) : (O x).card ≤ π.range.index * n := by
      obtain ⟨B,hB,hb⟩ := outer_cover Q π ρ hl (hc x (ht x.property))
      apply le_trans _ hB
      apply Finset.card_le_card
      intro U hu
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hu
      exact hb j
    calc
      _ ≤ ∑ x : T, (O x).card := Finset.card_biUnion_le
      _ ≤ ∑ _x : T, π.range.index * n := Finset.sum_le_sum fun x _ => bound x
      _ = Fintype.card T * (π.range.index * n) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hi.fintype_card_le_finrank
  · intro U hu
    obtain ⟨x,j,rfl⟩ := cases U hu
    refine ⟨Q.act j x,fun h => hi.ne_zero x ((Q.act j).injective (h.trans (map_zero _).symm)),?_⟩
    change (K ∙ (x : V)).map (Q.act j).toLinearMap = _
    rw [Submodule.map_span,Set.image_singleton]
    rfl
  · intro U hu j
    obtain ⟨x,k,rfl⟩ := cases U hu
    rw [← RightAction.act_mul]
    exact mem _ _
  rw [eq_top_iff,← hs,← hsp]
  apply Submodule.span_le.mpr
  intro x hx
  have h := mem ⟨x,hx⟩ 1
  rw [RightAction.act_one] at h
  exact (le_sSup (s := (L : Set (Submodule K V))) h) (Submodule.mem_span_singleton_self _)

end GI.LogSquared.Classical.Natural
