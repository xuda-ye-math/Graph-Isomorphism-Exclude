module

public import GITheory.FPT.Scale

@[expose] public section

/-!
# Rectangular shears survive passage to a central quotient
-/

namespace GI.LogSquared.Models
open Matrix GI.ClassicalGroup
open scoped MatrixGroups

variable {T F : Type} [Group T] [Field F]

variable {k : ℕ}

def shear (A : Matrix (Fin k) (Fin k) F) : SpecialLinearGroup (Pair k) F :=
  ⟨fromBlocks 1 A 0 1, by rw [det_fromBlocks_zero₂₁, det_one, one_mul]⟩

theorem shear_add (A B : Matrix (Fin k) (Fin k) F) :
    shear (A+B) = shear A * shear B := by
  apply Subtype.ext
  change fromBlocks 1 (A+B) 0 1 = fromBlocks 1 A 0 1 * fromBlocks 1 B 0 1
  simp [fromBlocks_multiply, add_comm]

theorem shear_central (A : Matrix (Fin k) (Fin k) F)
    (h : shear A ∈ Subgroup.center (SpecialLinearGroup (Pair k) F)) : A = 0 := by
  ext i j
  have e := SpecialLinearGroup.scalar_eq_self_of_mem_center h (.inl i)
  have he := congrArg (fun M : Matrix (Pair k) (Pair k) F => M (.inl i) (.inr j)) e
  simpa [shear, scalar_apply] using he.symm

theorem shear_injective (p : SpecialLinearGroup (Pair k) F →* T)
    (hp : p.ker ≤ Subgroup.center _) :
    Function.Injective (fun A => p (shear A)) := by
  intro A B he
  change p (shear A) = p (shear B) at he
  apply sub_eq_zero.mp
  apply shear_central
  apply hp
  rw [MonoidHom.mem_ker]
  apply mul_right_cancel (b := p (shear B))
  rw [← map_mul, ← shear_add, sub_add_cancel, one_mul, he]

theorem shear_order [Finite T] [Finite F] (p : SpecialLinearGroup (Pair k) F →* T)
    (hp : p.ker ≤ Subgroup.center _) : Nat.card F ^ (k*k) ≤ Nat.card T := by
  simpa only [Matrix.card_matrix, Nat.card_fin] using
    Nat.card_le_card_of_injective _ (shear_injective p hp)

end GI.LogSquared.Models

