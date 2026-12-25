module

public import GITheory.Group.Suzuki.Action.Sylow
public import GITheory.Group.Height.Outer.Opposite.RankOne

@[expose] public section

/-!
# The ordered pair of opposite Suzuki subgroups

An inner correction puts each automorphism into the ordered pair
stabilizer. Its restriction to translations is faithful in a simple
group. The common normalizer is exactly the diagonal torus.
-/

namespace GI.Suzuki

open Subgroup GI.Height.OuterBudget.Opposite
variable {F : Type*} [Field F] {π : F ≃+* F} (hπ : ∀ x, π (π x) = x^2)

abbrev V := turn (U hπ) (weyl π)

abbrev A := pair (U hπ) (V hπ)

theorem opposite_ne : V hπ ≠ U hπ :=
  fun he => weyl_not_normalizer hπ (mem_normalizer_iff_map_conj_eq.mpr he)

theorem conjugates (g : group π) :
    turn (U hπ) g = U hπ ∨ ∃ u ∈ U hπ, turn (U hπ) g = turn (U hπ) (u * weyl π) := by
  rcases cells hπ g with h | ⟨a,b,k,hk,rfl⟩
  · exact Or.inl (mem_normalizer_iff_map_conj_eq.mp (B_le_normalizer hπ h))
  have he : turn (U hπ) k = U hπ :=
    mem_normalizer_iff_map_conj_eq.mp (B_le_normalizer hπ hk)
  exact Or.inr ⟨_,shift_mem_U hπ a b,by rw [turn_mul,he]⟩

theorem normalize_pair [Finite F] (a : MulAut (group π)) :
    ∃ t : group π, MulAut.conj t * a ∈ A hπ :=
  rank_one (U_sylow hπ) (opposite_ne hπ) (conjugates hπ) a

theorem pair_ext [IsSimpleGroup (group π)] (a : A hπ)
    (ha : ∀ x ∈ U hπ, a.val x = x) : a = 1 :=
  rank_one_ext (opposite_ne hπ) (conjugates hπ) a ha

theorem common_eq : common (U hπ) (V hπ) = (diagonalHom π).range := by
  ext g
  rw [common,mem_inf,V,turn,← map_equiv_normalizer_eq,normalizer_U,mem_map_equiv]
  change (g ∈ B hπ ∧ (weyl π)⁻¹ * g * weyl π ∈ B hπ) ↔ _
  rw [weyl_inv]
  refine ⟨fun h => opposite_intersection hπ h.1 h.2,?_⟩
  rintro ⟨c,rfl⟩
  exact ⟨diagonal_mem_B hπ c,weyl_diagonal_mem_B hπ c⟩

theorem torus_cyclic [Finite F] : IsCyclic (common (U hπ) (V hπ)) := by
  rw [common_eq]
  exact isCyclic_of_surjective (diagonalHom π).rangeRestrict
    (diagonalHom π).rangeRestrict_surjective

theorem fixes_diagonal [Finite F] (a : A hπ) (ha : a ∈ commutator (A hπ))
    (c : Fˣ) : a.val (diagonal π c) = diagonal π c := by
  let _ := torus_cyclic hπ
  apply commutator_common a ha
  rw [common_eq]
  exact ⟨c,rfl⟩

end GI.Suzuki
