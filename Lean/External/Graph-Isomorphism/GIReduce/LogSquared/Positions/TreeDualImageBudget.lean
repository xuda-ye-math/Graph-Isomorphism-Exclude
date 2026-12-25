module

public import GIReduce.LogSquared.Positions.TreeDualImageTest

@[expose] public section

/-!
# Prime dimension of the extended subspace and total cost over the transversal
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
namespace DualAxis
open GI.Vector.Source GI.Linear GI.RadicalFree Subgroup
open GI.Abelian.Heavy.Normalizer
open scoped GI.Linear
open Function GI.FiniteAlgebra GI.LogSquared.Classical.Natural Module Polynomial
variable {F V G H : Type} [Field F] [AddCommGroup V] [Module F V] [Group G] [Group H]
    (A : ProjectiveRight F G V) (f : G →* H) {n : ℕ}
variable (E : Type) [Field E] [Algebra F E]

def spaceSet (U W : Submodule F V) := {g | A.subspaces.act U g = W}

theorem space_closed (U W : Submodule F V) : TernaryClosed (spaceSet A U W) := by
  intro g h k hg hh hk
  change A.subspaces.act U g = W at hg
  change A.subspaces.act U h = W at hh
  change A.subspaces.act U (g*h⁻¹*k) = W
  rw [RightAction.act_mul,RightAction.act_mul,hg,← hh,← RightAction.act_mul _ _ h h⁻¹,
    mul_inv_cancel,RightAction.act_one,hh]
  exact hk

def extendedSet (U W : Submodule F V) (L : Subgroup G) (t : G) :=
  spaceSet ((extendAction A E).comap L.subtype) (U.baseChange E)
    ((A.subspaces.act W t⁻¹).baseChange E)

variable (k : Type) [Field k] [Algebra k F] [Algebra k E] [IsScalarTower k F E]

theorem extended_size :
    finrank k E * finrank E (TensorProduct F E V) =
      finrank F E * (finrank k F * finrank F V) := by
  rw [Module.finrank_baseChange,← Module.finrank_mul_finrank k F E]
  ring

theorem extended_rank (U : Submodule F V) :
    finrank E (U.baseChange E) = finrank F U := by
  have hi : Injective (U.subtype.baseChange E) :=
    Module.Flat.lTensor_preserves_injective_linearMap U.subtype U.subtype_injective
  exact (LinearMap.finrank_range_of_inj hi).trans Module.finrank_baseChange

theorem extended_charge (U : Submodule F V) :
    Cut.charge (finrank k E) (U.baseChange E) =
      finrank F E * Cut.charge (finrank k F) U := by
  rw [Cut.charge,Cut.charge,extended_rank,Module.finrank_baseChange,
    ← Module.finrank_mul_finrank k F E]
  ring

theorem sweep_size (U : Submodule F V) {m M : ℕ} (hl : m ≤ M) (he : finrank F E ≤ M^2) :
    m * Cut.charge (finrank k E) (U.baseChange E) ≤
      M^3 * Cut.charge (finrank k F) U := by
  rw [extended_charge,← mul_assoc]
  exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul hl he).trans_eq (by ring))

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

