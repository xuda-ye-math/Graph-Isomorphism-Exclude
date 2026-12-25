module

public import GIReduce.LogSquared.Positions.TreeCutStripEquation

@[expose] public section

/-!
# Combined dimension charge and full-coset restoration for a split array
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Cut
open Module GI.FiniteAlgebra GI.FiniteAlgebra.Transport
variable {F V W R G : Type} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] [AddCommGroup R] [Module F R] [Group G]
open Blocks.Sections
variable (A : Strip F G V W) (ha : Coherent A)
    (x y : R →ₗ[F] V) (b t : W →ₗ[F] V)

variable [FiniteDimensional F V] [FiniteDimensional F R] [FiniteDimensional F W] (e : ℕ)

theorem strip_price :
    charge e x.range + e * finrank F ((W →ₗ[F] V) ⧸ freeSpace W x.range) ≤
    e * finrank F ((R × W) →ₗ[F] V) := by
  have h := x.range.finrank_quotient_add_finrank
  have le : finrank F (V ⧸ x.range) ≤ finrank F V := by omega
  rw [residual_rank,Stack.charge,Module.finrank_prod,add_mul,mul_add]
  exact Nat.add_le_add (by simpa only [Stack.charge] using column_budget x e)
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ le))

variable [Finite G] {K Q : Type} [Group K] {R₀ : Q → Type} {fee : Q → ℕ}
    (j : G →* K) (hj : Function.Injective j)

def stripPlan
    (first : Plan R₀ fee (labels (coverOf A.left) x.range y.range) (charge e x.range))
    (aff : Affine F K R₀ fee e) :
    Plan R₀ fee (stripLabels A x y b t) (e * finrank F ((R × W) →ₗ[F] V)) := by
  have needed : stripLabels A x y b t ⊆ labels (coverOf A.left) x.range y.range :=
    fun g h => ((strip_test A x y b t g).mp h).1
  refine widen (sequence needed first ?_) (strip_price x e)
  intro c hc
  let a := aff (j.comp (Tail.group c).subtype) (hj.comp Subtype.val_injective)
    (stripEquation A ha x y b t c hc)
  exact finish (rename a (strip_fibre A ha x y b t c hc))
    (returnInside c (needed.trans hc.ge))

end Cut

end Mixed
end GI.LogSquared.Positions
end

