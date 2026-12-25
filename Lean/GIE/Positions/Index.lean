module

public import Isomorphism.LogSquared.LeafRAM.SlotSurvey

@[expose] public section

/-! # Index costs of prescribed images, including a restricted normalizer -/

noncomputable section
namespace GIE.Positions

open GI GI.FiniteAlgebra GI.Vector.Coordinates Module
variable {K G T V : Type} [Field K] [Group G] [Group T] [AddCommGroup V] [Module K V]

open Alternating Equiv

theorem index_by {X : Type} [Finite X] (H : Subgroup G) (f : G → X)
    (test : ∀ g h, f g = f h → g⁻¹ * h ∈ H) : H.index ≤ Nat.card X := by
  rw [Subgroup.index_eq_card]
  apply Nat.card_le_card_of_injective (fun g : G ⧸ H => f g.out)
  intro g h e
  simpa only [Quotient.out_eq'] using QuotientGroup.eq.mpr (test g.out h.out e)

theorem pull_index [Finite T] (H : Subgroup T) (f : G →* T) :
    (H.comap f).index ≤ H.index := by
  rw [Subgroup.index_eq_card H]
  apply index_by _ (fun g => (↑(f g) : T ⧸ H))
  intro g h e
  rw [Subgroup.mem_comap,map_mul,map_inv]
  exact QuotientGroup.eq.mp e

theorem off_index {j : ℕ} (D : Finset (Fin j)) :
    (unused D).index ≤ j ^ D.card := by
  have h : Nat.card (D → Fin j) = j ^ D.card := by simp
  rw [← h]
  apply index_by _ (fun g d => g.val d.val)
  intro g h e
  rw [mem_unused]
  intro i hi
  change g.val⁻¹ (h.val i) = i
  rw [Perm.inv_eq_iff_eq]
  exact (congrFun e ⟨i,hi⟩).symm

theorem fix_index {X : Type} [Finite X] (π : G →* Perm X) (x : X) :
    (SlotOrbit.Fix π x).index ≤ Nat.card X := by
  apply index_by _ (fun g => π g x)
  intro g h e
  rw [SlotOrbit.mem_fix,map_mul,map_inv,Perm.mul_apply,Perm.inv_eq_iff_eq,e]

def rotations {j : ℕ} (e : T ≃* alternatingGroup (Fin j)) (D : Finset (Fin j)) :
    Subgroup (MulAut T) := ((unused D).comap e.toMonoidHom).map MulAut.conj

theorem rotation_bound [IsSimpleGroup T] [Group.IsPerfect T] {j : ℕ} (hj : 7 ≤ j)
    (e : T ≃* alternatingGroup (Fin j)) (D : Finset (Fin j)) :
    (rotations e D).index ≤ 2 * j ^ D.card := by
  have ho : (MulAut.conj (G := T)).range.index = 2 := by
    rw [Subgroup.index_eq_card]
    exact Simple.NaturalAlternating.outer_card (T := T) ⟨j,hj,⟨e⟩⟩
  rw [rotations,Subgroup.index_map_of_injective _ Simple.conj_injective,
    Subgroup.index_comap_of_surjective _ e.surjective,ho,mul_comm]
  exact Nat.mul_le_mul_left _ (off_index D)

end GIE.Positions
