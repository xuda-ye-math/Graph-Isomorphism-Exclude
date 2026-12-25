module

public import GITheory.LogSquared.Models.Parameters
public import Mathlib.LinearAlgebra.QuadraticForm.Basis
public import Mathlib.LinearAlgebra.Matrix.BilinearForm

@[expose] public section

/-!
# Listing matrix and quadratic-form candidates without division by two
-/

namespace GI.LogSquared.Models
open Matrix GI.ClassicalGroup
open scoped MatrixGroups

variable {T F : Type} [Group T] [Field F]

open GI.LogSquared.Classical.Twist.Data

def arrays {A : Type} (u : List A) (m : ℕ) : List (Matrix (Fin m) (Fin m) A) :=
  (tuples (tuples u m) m).map Matrix.of

theorem arrays_all {A : Type} {u : List A} (hu : ∀ a, a ∈ u) (m : ℕ)
    (M : Matrix (Fin m) (Fin m) A) : M ∈ arrays u m :=
  List.mem_map.mpr ⟨fun i j => M i j, tuples_all (tuples_all hu m) m _,rfl⟩

theorem arrays_size {A : Type} (u : List A) (m : ℕ) :
    (arrays u m).length = u.length ^ (m*m) := by
  rw [arrays,List.length_map,tuples_size,tuples_size,← pow_mul]

omit [Field F] in
theorem Sizes.arrays {m : ℕ} (h : Sizes T F m) {u : List F} (hn : u.length = Nat.card F) :
    (Models.arrays u m).length ≤ Nat.card T ^ 64 := by
  rw [arrays_size,hn]
  exact h.matrices

variable {m : ℕ}

noncomputable def quadratic (M : Matrix (Fin m) (Fin m) F) :
    QuadraticForm F (Fin m → F) := (Matrix.toBilin' M).toQuadraticMap

theorem quadratic_apply (M : Matrix (Fin m) (Fin m) F) (x : Fin m → F) :
    quadratic M x = x ⬝ᵥ M *ᵥ x := Matrix.toBilin'_apply' M x x

theorem quadratic_all {u : List F} (hu : ∀ x, x ∈ u)
    (Q : QuadraticForm F (Fin m → F)) : ∃ M ∈ arrays u m, quadratic M = Q := by
  obtain ⟨B,rfl⟩ := LinearMap.BilinMap.toQuadraticMap_surjective Q
  obtain ⟨M,rfl⟩ := Matrix.toBilin'.surjective B
  exact ⟨M,arrays_all hu m M,rfl⟩

end GI.LogSquared.Models

