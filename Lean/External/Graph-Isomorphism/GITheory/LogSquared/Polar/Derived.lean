module

public import GITheory.LogSquared.Polar.Common
public import GITheory.Group.Classical.Derived

@[expose] public section

/-!
# Every folded shear is already in the derived group

Each parameter matrix unit, even a diagonal one, is a single
congruence difference. We first work in the full isometry group.
-/

set_option autoImplicit false
namespace GI.LogSquared.Polar
open Matrix GI.LogSquared.Dense
open scoped MatrixGroups
variable {F : Type} [Field F] {k l m : ℕ} (σ : F ≃+* F) (δ : F)
variable {G : Type} [Group G]
open scoped commutatorElement

theorem row_change {p i j : Fin k} (h : i ≠ j) (x : F) :
    changeBy p i 1 1 (single i j x) = single p j x := by
  by_cases he : p = j
  · subst p
    ext a b
    by_cases ha : a = j
    · subst a
      by_cases hb : b = j
      · subst b
        rw [corner]
        simp [h,h.symm]
      rw [horizontal _ _ _ hb]
      simp [Ne.symm hb]
    by_cases hb : b = j
    · subst b
      rw [vertical _ _ _ ha]
      simp [h.symm,Ne.symm ha]
    rw [off _ _ _ ha hb]
    simp [Ne.symm ha]
  exact move_left h he x

variable {σ} {u : Shears F G k} {L : SL(k,F) → G}
    (hc : Covariant σ u L) (K : Subgroup G)
    (hu : ∀ X, u.act X ∈ K) (hl : ∀ g, L g ∈ K)

include hc hu hl

theorem shear_commutator {p i : Fin k} (h : p ≠ i) (X : Square F k) :
    u.act (changeBy p i 1 1 X) ∈ ⁅K,K⁆ := by
  let g := SpecialLinearGroup.transvection h (1 : F)
  have he : g.val * X * adj σ g.val - X = changeBy p i 1 1 X := by
    change transvection p i 1 * X * adj σ (transvection p i 1) - X = _
    rw [adj_elementary,map_one]
    rfl
  have hm := Subgroup.commutator_mem_commutator (hl g) (hu X)
  rw [commutatorElement_def,hc,mul_inv_cancel_right] at hm
  have ha (A : Square F k) : u.act (A-X) = u.act A * (u.act X)⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq,← u.add,sub_add_cancel]
  rwa [← he,ha]

theorem shear_derived (hk : 4 ≤ k) (X : Square F k) : u.act X ∈ ⁅K,K⁆ := by
  change X ∈ u.permitted ⁅K,K⁆
  rw [matrix_eq_sum_single X]
  refine (u.permitted _).sum_mem fun a _ => (u.permitted _).sum_mem fun b _ => ?_
  obtain ⟨i,hia,hib,_⟩ := spare hk a b a
  rw [← row_change hib (p := a)]
  exact shear_commutator hc K hu hl hia.symm _

end GI.LogSquared.Polar
