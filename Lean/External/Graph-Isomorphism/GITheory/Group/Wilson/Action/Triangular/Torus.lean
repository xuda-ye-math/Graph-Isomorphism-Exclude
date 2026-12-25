module

public import GITheory.Group.Wilson.Action.Triangular.Roots
public import GITheory.Group.Wilson.Action.Torus.Basic

@[expose] public section

/-!
# Separation after adjoining the split torus

The torus preserves each coordinate flag. Hence an element of
the opposite unipotent subgroup lying in the subgroup generated
by one half-circle and the torus must be the identity.
-/

namespace GI.Wilson

open Triangular

variable {F : Type*} [Field F] {τ : F ≃+* F}

theorem torus_depth (τ : F ≃+* F) (r : Point → ℕ) (a b : Fˣ) :
    Depth r 0 (torus τ a b) := by
  intro x i hx
  rw [torus_apply,hx i le_rfl,mul_zero]

variable [CharP F 2]

theorem H_le_flag (τ : F ≃+* F) (r : Point → ℕ) :
    H τ ≤ (flag F r 0).subgroupOf (group τ) := by
  intro g hg
  obtain ⟨a,b,he⟩ := (mem_H τ g).mp hg
  rw [Subgroup.mem_subgroupOf,← he]
  exact ⟨torus_depth τ r a b,by rw [torus_inv]; exact torus_depth τ r _ _⟩

theorem positive_sup_H_le_flag (hτ : Twist τ) :
    positive hτ ⊔ H τ ≤ (flag F level 0).subgroupOf (group τ) :=
  sup_le ((positive_le_flag hτ).trans
    (Subgroup.subgroupOf_mono _ (flag_anti F level (Nat.zero_le 1)))) (H_le_flag τ level)

theorem negative_sup_H_le_flag (hτ : Twist τ) :
    negative hτ ⊔ H τ ≤ (flag F opposite 0).subgroupOf (group τ) :=
  sup_le ((negative_le_flag hτ).trans
    (Subgroup.subgroupOf_mono _ (flag_anti F opposite (Nat.zero_le 1)))) (H_le_flag τ opposite)

theorem negative_disjoint_positive_sup_H (hτ : Twist τ) :
    Disjoint (negative hτ) (positive hτ ⊔ H τ) := by
  apply Subgroup.disjoint_def.mpr
  intro x hx hy
  exact Subtype.ext (separation (fun i j => (opposite_lt i j).mp)
    (positive_sup_H_le_flag hτ hy).1 (negative_depth hτ hx))

theorem positive_disjoint_negative_sup_H (hτ : Twist τ) :
    Disjoint (positive hτ) (negative hτ ⊔ H τ) := by
  apply Subgroup.disjoint_def.mpr
  intro x hx hy
  exact Subtype.ext (separation (fun i j => (opposite_lt j i).mpr)
    (negative_sup_H_le_flag hτ hy).1 (positive_depth hτ hx))

theorem positive_disjoint_H (hτ : Twist τ) : Disjoint (positive hτ) (H τ) :=
  (positive_disjoint_negative_sup_H hτ).mono_right le_sup_right

theorem negative_disjoint_H (hτ : Twist τ) : Disjoint (negative hτ) (H τ) :=
  (negative_disjoint_positive_sup_H hτ).mono_right le_sup_right

end GI.Wilson
