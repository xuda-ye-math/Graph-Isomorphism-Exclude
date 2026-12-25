module

public import GIReduce.Bound.Ordinary.TopPrincipal.Decompose.Refinement
public import GIReduce.Bound.Ordinary.TopPrincipal.Decompose.ChangeLift

@[expose] public section

/-!
# Compatibility of local motions after refinement

On a refined layer, conjugating a simple coordinate in the original
layer agrees with its new local lift. On a retained layer, the
extended action agrees projectively with the original action.
-/

noncomputable section

namespace GI.Vector.Coordinates.Decompose

open Module GI.FiniteAlgebra
open scoped TensorProduct

variable {X G K U J B : Type} [Field K] [AddCommGroup U] [Module K U] [Group G]
    {ρ : LinearRight K G U} {n : X → ℕ}
    (S : System ρ 1 (fun i => Fin (n i) → K)) (p : J → X) (q : B → X)
    (Y : J → Type)

namespace Refinement

variable {S p q Y} (R : Refinement S p q Y)

theorem realizes (g : G) (j : J) (y : Y j) (A : End K (Fin (R.r j (R.τ j g y)) → K)) :
    R.sub j y (LinearEquiv.conjAlgEquiv K (R.system.lift g (.inl ⟨j,y⟩)) A) =
      (S.lift g (p j)).conj (R.sub j (R.τ j g y) A) := by
  apply S.hi (p j)
  exact (R.system.realizes g (.inl ⟨j,y⟩) A).trans
    (S.realizes g (p j) (R.sub j (R.τ j g y) A)).symm

theorem other [Module.Finite K U] [Nontrivial U] (E : Type) [Field E] [Algebra K E]
    (g : G) (j : B) :
    ∃ c : Eˣ, ∀ v, (R.system.change E).lift g (.inr j) (Isotropic.e K E (n (q j)) v) =
      (c : E) • Isotropic.e K E (n (q j)) (((S.lift g (q j)).baseChange K E _ _) v) :=
  R.system.change_lift_of E g (.inr j) (S.lift g (q j)) (S.realizes g (q j))

end Refinement
end GI.Vector.Coordinates.Decompose
