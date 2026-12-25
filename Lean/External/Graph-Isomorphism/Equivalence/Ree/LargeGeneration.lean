module

public import Equivalence.Ree.LargeMatrices
public import Equivalence.Ree.Generation
public import GITheory.Group.Wilson.Action.Long.Span
public import GITheory.Group.Wilson.Action.Membership

@[expose] public section

/-!
# The large Ree fixed group and Wilson's group

This comparison includes the field of order two. Passage to the derived
group for the Tits case is deferred until after identification of the
whole fixed group.
-/

noncomputable section

namespace GI.Equivalence.Ree

open _root_.CFSG.Blueprint.Chevalley _root_.CFSG.LieType.Chevalley
open _root_.CFSG.LieType.Ree _root_.CFSG.LieType.Ree.ReeTag
open GI.Wilson GI.Wilson.Point

namespace Large

variable {K : Type} [Field K] [CharP K 2] [Finite K] {a : ℕ}

local notation "θ" => iterateFrobeniusEquiv K 2 (a+1)

theorem long_le (hK : Nat.card K = 2 ^ (2*a+1)) (S : Subgroup (ModGL .F4 K)) :
    F4.reeFixedOrbitUnipotent K a (0 : Fin 2) ≤ S ↔ ∀ u, (longWord θ u).val ∈ S := by
  let _ : Fintype K := Fintype.ofFinite K
  have hinv (u : K) : (θ u) ^ 2 ^ a = u := by
    rw [iterateFrobeniusEquiv_def, ← pow_mul, ← pow_add, show a+1+a = 2*a+1 by omega,
      ← hK, Nat.card_eq_fintype_card, FiniteField.pow_card]
  have he (u : K) : (longWord θ u).val =
      xUnit F4.tag K largeReeI1 (θ u) * xUnit F4.tag K largeReeI4 ((θ u) ^ 2 ^ a) := by
    rw [hinv]
    rfl
  constructor
  · intro h u
    apply h
    rw [he]
    change _ ∈ (F4.reeFixedOrbitUnipotent K a (0 : Fin 2) : Set (ModGL F4.tag K))
    erw [coe_reeFixedOrbitUnipotent_zero hK]
    exact ⟨θ u, rfl⟩
  · intro h x hx
    have hx' : x ∈ (F4.reeFixedOrbitUnipotent K a (0 : Fin 2) : Set _) := hx
    erw [coe_reeFixedOrbitUnipotent_zero hK] at hx'
    obtain ⟨c, rfl⟩ := hx'
    obtain ⟨u, rfl⟩ := (θ).surjective c
    have hh := h u
    rw [he] at hh
    exact hh

theorem short_le (hK : Nat.card K = 2 ^ (2*a+1)) (S : Subgroup (ModGL .F4 K)) :
    F4.reeFixedOrbitUnipotent K a (1 : Fin 2) ≤ S ↔ ∀ u b, (shortWord θ u b).val ∈ S := by
  have h := (large_Ree_B2_fixed_coordinates a K hK).1
  have hθ : Twist θ := iterate_twist hK
  constructor
  · intro hs u b
    rw [shortWord_val hθ]
    exact hs (h.mapsTo (x := (u, b + u * θ u)) (Set.mem_univ _))
  · intro hs x hx
    obtain ⟨⟨u, b⟩, _, rfl⟩ := h.surjOn hx
    have hh := hs u (b + u * θ u)
    rw [shortWord_val hθ, add_assoc, CharTwo.add_self_eq_zero, add_zero] at hh
    exact hh

theorem fixed_le (hK : Nat.card K = 2 ^ (2*a+1)) (S : Subgroup (ModGL .F4 K)) :
    F4.reeGamma K a ≤ S ↔
    (orbitLift .F4 K (0 : Fin 2)).val ∈ S ∧ (orbitLift .F4 K (1 : Fin 2)).val ∈ S ∧
    (∀ u, (longWord θ u).val ∈ S) ∧ (∀ u b, (shortWord θ u b).val ∈ S) := by
  rw [← long_le hK, ← short_le hK]
  constructor
  · intro h
    exact ⟨h (orbit_mem _), h (orbit_mem _),
      le_sup_left.trans ((reeLocalBlock_le_reeGamma _).trans h),
      le_sup_left.trans ((reeLocalBlock_le_reeGamma _).trans h)⟩
  · rintro ⟨hw, hw', hu, hu'⟩
    rw [large_Ree_simple_pair_generation a K hK]
    exact sup_le (block_le _ hw hu) (block_le _ hw' hu')

theorem wilson_le {τ : K ≃+* K} (ht : Twist τ) (S : Subgroup (Ambient K)) :
    Wilson.group τ ≤ S ↔ sigma K ∈ S ∧ rho K ∈ S ∧
      (∀ u, long τ u ∈ S) ∧ (∀ u b, swift ht u b ∈ S) := by
  constructor
  · exact fun h => ⟨h (sigma_mem τ), h (rho_mem τ),
      fun u => h (long_mem τ u), fun u b => h (swift_mem ht u b)⟩
  · rintro ⟨hs, hr, hl, hu⟩
    apply le_of_simple_roots ht
    · rintro _ ⟨u, b, rfl⟩
      rw [rootElt_short]
      exact hu u b
    · rintro _ ⟨u, b, rfl⟩
      rw [rootElt_long]
      exact hl u
    · rintro _ ⟨u, b, rfl⟩
      change spin K 4 (swift ht u b) ∈ S
      rw [← rho_swift]
      exact S.mul_mem (S.mul_mem hr (hu u b)) (S.inv_mem hr)
    · rintro _ ⟨u, b, rfl⟩
      change spin K 4 (long τ u) ∈ S
      rw [← sigma_long]
      exact S.mul_mem (S.mul_mem hs (hl u)) (S.inv_mem hs)

def fixedEquiv (hK : Nat.card K = 2 ^ (2*a+1)) : F4.reeGamma K a ≃* Wilson.group θ := by
  have hθ : Twist θ := iterate_twist hK
  refine generatedEquiv (rep K) faithful fun S => ?_
  refine (fixed_le hK (pull (rep K) S)).trans (Iff.trans ?_ (wilson_le hθ S).symm)
  have he (j : Fin 2) := mem_pull (rep K) S (orbitLift .F4 K j)
  refine and_congr ((he 0).trans (by rw [orbit_zero])) ?_
  refine and_congr ((he 1).trans (by rw [orbit_one])) ?_
  simp only [mem_pull, image_long, image_short hθ]

end Large

end GI.Equivalence.Ree
