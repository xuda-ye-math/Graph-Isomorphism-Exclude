module

public import Equivalence.Ree.SmallUnipotent
public import Equivalence.Ree.Generation

@[expose] public section

/-!
# Generation in type G₂

Compare the full positive group, the diagonal group and the one
representative of the relative Weyl group. The proof of the reverse
containment explicitly solves for all three parameters.
-/

noncomputable section

namespace GI.Equivalence.Ree

open _root_.CFSG.Blueprint.Chevalley _root_.CFSG.LieType.Chevalley
open _root_.CFSG.LieType.Ree _root_.CFSG.LieType.Ree.ReeTag
open GI.Simple.ClassicalBridge Matrix

namespace Small

variable {K : Type} [Field K] [CharP K 3] [Finite K] {a : ℕ}

local notation "π₀" => iterateFrobeniusEquiv K 3 a

theorem unipotent_le (hK : Nat.card K = 3 ^ (2*a+1)) (S : Subgroup (ModGL .G2 K)) :
    G2.reeFixedPosUnipotent K a ≤ S ↔ ∀ x y z, (shiftWord π₀ x y z).val ∈ S := by
  have h := (small_Ree_positive_fixed_coordinates a K hK).1
  have hπ : GI.Ree.Twist π₀ := GI.Ree.iterate_twist a hK
  constructor
  · intro hs x y z
    rw [shiftWord_val hπ]
    exact hs (h.mapsTo (x := (π₀ x, π₀ y + π₀ x * x, π₀ z + π₀ x ^ 2 * x)) (Set.mem_univ _))
  · intro hs w hw
    obtain ⟨⟨t,b,c⟩, _, rfl⟩ := h.surjOn hw
    obtain ⟨x, rfl⟩ := (π₀).surjective t
    obtain ⟨y, hy⟩ := (π₀).surjective (b - π₀ x * x)
    obtain ⟨z, hz⟩ := (π₀).surjective (c - π₀ x ^ 2 * x)
    have hh := hs x y z
    rw [shiftWord_val hπ, hy, hz, sub_add_cancel, sub_add_cancel] at hh
    exact hh

theorem diagonal_le (hK : Nat.card K = 3 ^ (2*a+1)) (S : Subgroup (ModGL .G2 K)) :
    G2.reeFixedTorus K a ≤ S ↔ ∀ u, (diagonalWord a u).val ∈ S := by
  constructor
  · exact fun h u => h (smallReeTorusElt_mem hK u)
  · intro h g hg
    obtain ⟨u, rfl⟩ := exists_smallReeTorusElt_eq hg
    exact h u

theorem fixed_le (hK : Nat.card K = 3 ^ (2*a+1)) (S : Subgroup (ModGL .G2 K)) :
    G2.reeGamma K a ≤ S ↔
      ((∀ u, (diagonalWord a u).val ∈ S) ∧ (∀ x y z, (shiftWord π₀ x y z).val ∈ S)) ∧
      (orbitLift .G2 K (0 : Fin 1)).val ∈ S := by
  rw [← unipotent_le hK, ← diagonal_le hK]
  erw [reeGamma_eq_sup_closure, reeFixedBorel_eq_sup, sup_le_iff, sup_le_iff, Subgroup.closure_le]
  refine and_congr Iff.rfl ⟨fun h => ?_, fun h => ?_⟩
  · erw [orbitLift_val]
    exact h ⟨(0 : Fin 1), rfl⟩
  · rintro _ ⟨j, rfl⟩
    change Fin 1 at j
    obtain rfl := Subsingleton.elim j 0
    erw [orbitLift_val] at h
    exact h

omit [Finite K] in
theorem matrix_le {π : K ≃+* K} (hπ : GI.Ree.Twist π)
    (S : Subgroup (GI.Ree.Mat K)ˣ) :
    GI.Ree.group π ≤ S ↔
      ((∀ u, (GI.Ree.diagonal π u).val ∈ S) ∧
      (∀ x y z, (GI.Ree.shift π x y z).val ∈ S)) ∧ (GI.Ree.weyl π).val ∈ S := by
  constructor
  · exact fun h => ⟨⟨fun u => h (GI.Ree.diagonal π u).property,
      fun x y z => h (GI.Ree.shift π x y z).property⟩, h (GI.Ree.weyl π).property⟩
  · rintro ⟨⟨hd, hu⟩, hw⟩
    have he : S.subgroupOf (GI.Ree.group π) = ⊤ := by
      apply GI.Ree.U_H_weyl_generate hπ _ _ hw
      · rintro _ ⟨x, y, z, rfl⟩
        exact hu x y z
      · rintro _ ⟨u, rfl⟩
        exact hd u
    intro g hg
    have hm : (⟨g, hg⟩ : GI.Ree.group π) ∈ S.subgroupOf (GI.Ree.group π) := by
      rw [he]
      exact Subgroup.mem_top _
    exact hm

def fixedEquiv (hK : Nat.card K = 3 ^ (2*a+1)) : G2.reeGamma K a ≃* GI.Ree.group π₀ := by
  have hπ : GI.Ree.Twist π₀ := GI.Ree.iterate_twist a hK
  refine generatedEquiv (matrix K) matrix_injective fun S => ?_
  refine (fixed_le hK (pull (matrix K) S)).trans (Iff.trans ?_ (matrix_le hπ S).symm)
  refine and_congr ?_ ((mem_pull (matrix K) S (orbitLift .G2 K (0 : Fin 1))).trans
    (by rw [image_weyl π₀]))
  simp only [mem_pull, image_diagonal, image_shift]

end Small

end GI.Equivalence.Ree
