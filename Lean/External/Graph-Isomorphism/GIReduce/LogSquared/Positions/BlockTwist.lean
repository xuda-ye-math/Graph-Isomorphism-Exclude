module

public import GIReduce.LogSquared.Positions.BlockCompare
public import GITheory.Algebra.Finite.InnerMatrix

@[expose] public section

/-!
# Removing the inner correction from a center-fixing lift on rectangular arrays
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Blocks
open Module Matrix
variable {K : Type} [Field K] {c e : ℕ}
open GI.FiniteAlgebra
abbrev MatrixLift (K : Type) [Field K] (c e : ℕ) := Arrays K c e ≃ₗ[K] Arrays K c e

def intertwines (f : MatrixLift K c e) :=
  ∀ (M : Arrays K c e) (A : Arrays K e e), f (M*A) = f M * A

def postUnit (u : (Arrays K e e)ˣ) : MatrixLift K c e where
  toFun M := M * u.val
  invFun M := M * (↑u⁻¹ : Arrays K e e)
  left_inv M := by dsimp only; rw [Matrix.mul_assoc,Units.mul_inv,Matrix.mul_one]
  right_inv M := by dsimp only; rw [Matrix.mul_assoc,Units.inv_mul,Matrix.mul_one]
  map_add' M N := Matrix.add_mul M N _
  map_smul' a M := Matrix.smul_mul a M _

theorem untwist (f : MatrixLift K c e)
    (σ : Arrays K e e ≃+* Arrays K e e)
    (ht : ∀ M A, f (M*A) = f M * σ A) (u : (Arrays K e e)ˣ)
    (hu : ∀ A, σ A = u.val * A * (↑u⁻¹ : Arrays K e e)) :
    intertwines (f.trans (postUnit u)) := by
  intro M A
  change f (M*A) * u.val = f M * u.val * A
  rw [ht,hu,Matrix.mul_assoc (f M),Matrix.mul_assoc (u.val * A),Units.inv_mul,
    Matrix.mul_one,Matrix.mul_assoc]

theorem correction (i : Fin e) (f : MatrixLift K c e)
    (σ : Arrays K e e ≃+* Arrays K e e)
    (ht : ∀ M A, f (M*A) = f M * σ A)
    (hs : ∀ a : K, σ (scalar (Fin e) a) = scalar (Fin e) a) :
    ∃ u : (Arrays K e e)ˣ, intertwines (f.trans (postUnit u)) := by
  let _ : Nonempty (Fin e) := ⟨i⟩
  obtain ⟨u,hu⟩ := InnerMatrix.inner σ hs
  exact ⟨u,untwist f σ ht u hu⟩

end Blocks

end Mixed
end GI.LogSquared.Positions
end

