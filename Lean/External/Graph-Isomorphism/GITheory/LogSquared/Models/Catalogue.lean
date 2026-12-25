module

public import GITheory.LogSquared.Models.Small

@[expose] public section

/-!
# Sized presentations for the four natural families
-/

namespace GI.LogSquared.Models
open Matrix GI.ClassicalGroup
open scoped MatrixGroups

variable {T F : Type} [Group T] [Field F]

/-- A quotient equivalence retains its named cover. The field of the unitary
model is the full matrix field. The polar form in the fourth case must be
nondegenerate, even in characteristic two. -/
inductive Large (T : Type) [Group T] : Prop where
  | linear {n : ℕ} {F : Type} [Field F] [Finite F]
      (e : PSL(n,F) ≃* T) (sizes : Sizes T F n)
  | symplectic {n : ℕ} {F : Type} [Field F] [Finite F]
      (e : (symplecticGroup (Fin n) F ⧸ Subgroup.center (symplecticGroup (Fin n) F)) ≃* T)
      (sizes : Sizes T F (2*n))
  | unitary {n : ℕ} {F : Type} [Field F] [StarRing F] [Finite F]
      (star_moves : ∃ z : F, star z ≠ z)
      (e : (specialUnitaryGroup (Fin n) F ⧸
        Subgroup.center (specialUnitaryGroup (Fin n) F)) ≃* T)
      (sizes : Sizes T F n)
  | orthogonal {F V : Type} [Field F] [Finite F] [AddCommGroup V] [Module F V]
      [Finite V] (Q : QuadraticForm F V) (regular : Q.radical = ⊥)
      (polar : Q.polarBilin.Nondegenerate)
      (e : (Orthogonal.omegaGroup Q ⧸ Subgroup.center (Orthogonal.omegaGroup Q)) ≃* T)
      (sizes : Sizes T F (Module.finrank F V))

end GI.LogSquared.Models

