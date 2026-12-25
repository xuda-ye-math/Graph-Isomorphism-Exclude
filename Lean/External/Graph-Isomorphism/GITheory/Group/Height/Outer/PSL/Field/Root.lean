module

public import GITheory.Group.LinearRoot.Preserve
public import GITheory.Group.LinearRoot.RankTwo

@[expose] public section

/-!
# Coordinate root groups in dimension at least three

Root preservation is a property of an automorphism of the projective
group. It does not assume an action on vectors or matrices.
-/

namespace GI.Height.OuterBudget.Projective

open Matrix
open scoped MatrixGroups

variable {n : ℕ} {F : Type*} [Field F] {i j : Fin (n+3)}

def root (hij : i ≠ j) (a : F) : PSL(n+3,F) :=
  LinearRoot.proj (Fin (n+3)) F (SpecialLinearGroup.transvection hij a)

def Preserves (e : MulAut PSL(n+3,F)) : Prop :=
  ∀ (i j : Fin (n+3)) (hij : i ≠ j) (a : F), ∃ b : F, e (root hij a) = root hij b

theorem root_add (hij : i ≠ j) (a b : F) :
    root hij (a+b) = root hij a * root hij b := by
  rw [root,LinearRoot.add,map_mul]
  rfl

@[simp] theorem root_zero (hij : i ≠ j) : root hij (0 : F) = 1 := by
  rw [root,SpecialLinearGroup.transvection_coeff_zero,map_one]

theorem root_injective (hij : i ≠ j) : Function.Injective (root (F := F) hij) := by
  intro x y he
  have h : root hij (-y+x) = 1 := by rw [root_add,he,← root_add,neg_add_cancel,root_zero]
  exact (neg_add_eq_zero.mp (LinearRoot.survives _ _ ((QuotientGroup.eq_one_iff _).mp h))).symm

end GI.Height.OuterBudget.Projective
