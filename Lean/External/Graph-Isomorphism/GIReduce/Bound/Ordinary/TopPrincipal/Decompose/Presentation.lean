module

public import GIReduce.Bound.Ordinary.TopPrincipal.Selection.Permutation
public import GIReduce.Bound.Ordinary.TopPrincipal.Selection.Split
public import GIReduce.Bound.Ordinary.TopPrincipal.Formal.Tensor
public import GITheory.Algebra.Finite.Solvable.Conjugation

@[expose] public section

/-!
# A simultaneous realization of the selected algebras

The index action is the actual conjugation action of the selection.
Each local lift implements the given conjugation on the entire matrix
algebra of its slot.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Selection

open Module GI.FiniteAlgebra GI.Vector.Coordinates
open scoped TensorProduct

variable {p d a R : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {K : N.NormalNode} {B : N.Packing K a R}
    (z : Selection B) (E : Type) [Field E] [Algebra N.powerBase.K E]

structure Presentation where
  n : z.family.I → ℕ
  f : ∀ i, End E (Fin (n i) → E) →ₐ[E] End E (E ⊗[N.powerBase.K] N.V)
  hn : ∀ i, 2 ≤ n i
  hd : ∀ i, n i ^ 2 = N.action.slotDegree (z.family.U i)
  hi : ∀ i, Function.Injective (f i)
  hr : ∀ i, (f i).range = Algebra.adjoin E (Set.range fun u : z.family.U i =>
    (FourthPower.change E N.powerBase.representation).act u.val)
  lift : ∀ g i, (Fin (n (z.π g i)) → E) ≃ₗ[E] (Fin (n i) → E)
  one : ∀ i (v : ∀ j, Fin (n j) → E), lift 1 i (v (z.π 1 i)) = v i
  mul : ∀ g h i, ∃ c : Eˣ, ∀ v : ∀ j, Fin (n j) → E,
    lift (g*h) i (v (z.π (g*h) i)) =
      (c : E) • lift h i (lift g (z.π h i) (v (z.π g (z.π h i))))
  realizes : ∀ g i A, f i (LinearEquiv.conjAlgEquiv E (lift g i) A) =
    (FourthPower.change E N.powerBase.representation).onEnd.act g (f (z.π g i) A)

namespace Presentation

variable {z E} (S : z.Presentation E)

abbrev V (i : z.family.I) := Fin (S.n i) → E

def motion : TensorMotion E S.V N.G where
  π := z.π
  lift := S.lift
  one := S.one
  mul := S.mul

theorem dimension (i : z.family.I) :
    finrank E (S.V i) ^ 2 = N.action.slotDegree (z.family.U i) := by
  change finrank E (Fin (S.n i) → E) ^ 2 = _
  rw [finrank_pi,Fintype.card_fin,S.hd]

end Presentation
end GI.Vector.Affine.Frame.Selection
