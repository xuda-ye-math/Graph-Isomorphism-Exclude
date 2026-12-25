module

public import GIReduce.LogSquared.Tables.Adapted

@[expose] public section

/-!
# Invariant subspaces force zero rectangular blocks
-/

set_option autoImplicit false
namespace GI.LogSquared.Star.Linear
open Matrix GI.Tables
open scoped MatrixGroups

variable {F : Type} [Field F] {a b n r B : ℕ}

open GI.LogSquared.Models GI.Height.OuterBudget.Projective
variable {m : ℕ}


def basisChange (e : Space a b ≃ Fin m) (A : GL (Fin m) F) :
    Special F a b ≃* SL(m,F) :=
  (SpecialLinearGroup.reindex F e).trans (glSpecial A)

theorem conjugate_action (e : Space a b ≃ Fin m) (A : GL (Fin m) F)
    (x : Special F a b) (v : Vectors F m) :
    (basisChange e A x).val *ᵥ (A.val *ᵥ v) =
      A.val *ᵥ (Matrix.reindex e e x.val *ᵥ v) := by
  change (glSpecial A (SpecialLinearGroup.reindex F e x)).val *ᵥ _ = _
  rw [glSpecial_val, mulVec_mulVec, Matrix.mul_assoc, Units.inv_mul,
    Matrix.mul_one, mulVec_mulVec]
  rfl

def Invariant (H : Subgroup SL(m,F)) (U : Submodule F (Vectors F m)) : Prop :=
  ∀ g ∈ H, ∀ v ∈ U, g.val *ᵥ v ∈ U

theorem block_zero {X Y : Type} (s : X → Space a b) (t : Y → Space a b)
    (hne : ∀ i j, s i ≠ t j) (e : Space a b ≃ Fin m) (A : GL (Fin m) F)
    {H : Subgroup SL(m,F)} {U : Submodule F (Vectors F m)} (hu : Invariant H U)
    (hA : ∀ v, A.val *ᵥ v ∈ U ↔ ∀ i, v (e (s i)) = 0)
    (x : Special F a b) (hx : basisChange e A x ∈ H) (i : X) (j : Y) :
    x.val (s i) (t j) = 0 := by
  let v : Vectors F m := Pi.single (e (t j)) 1
  have hv : A.val *ᵥ v ∈ U := (hA v).mpr (by
    intro k
    simp [v, hne k j])
  have h := hu _ hx _ hv
  rw [conjugate_action] at h
  have he := (hA _).mp h i
  unfold v at he
  rw [Matrix.mulVec_single_one] at he
  change (Matrix.reindex e e x.val) (e (s i)) (e (t j)) = 0 at he
  simpa [Matrix.reindex_apply] using he

end GI.LogSquared.Star.Linear
