module

public import GIReduce.LogSquared.Positions.TreeCutStripException

@[expose] public section

/-!
# Affine comparison in the exceptional branch at the original prime dimension
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Cut
open Module GI.FiniteAlgebra GI.FiniteAlgebra.Transport
variable {F V W R G : Type} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] [AddCommGroup R] [Module F R] [Group G]
variable (A : Strip F G V W) (u : G → (R →ₗ[F] V))
variable (ho : OrbitLaws A u)
variable (hn : ¬ ∀ g, u g = 0) (m n : Arrays F R W V)

def bothEquation : Equation F G (Arrays F R W V) where
  linear := bothLinear A u ho hn
  delta g := rowMove A u m g - m
  law g h := by
    have hm : rowMove A u m (g*h) = rowMove A u (rowMove A u m g) h :=
      (singleAction A u ho hn).act_mul m g h
    change rowMove A u m (g*h) - m = bothParts A h (rowMove A u m g - m) +
      (rowMove A u m h - m)
    rw [hm,both_sub A u,sub_add_sub_cancel]
  target := n-m

theorem both_fibre :
    fibre (bothEquation A u ho hn m n) = blockLabels A u m n := by
  ext g
  change rowMove A u m g - m = n-m ↔ rowHit A u m n g
  rw [single_hit A u ho hn,sub_left_inj]

theorem array_rank [FiniteDimensional F R] [FiniteDimensional F W] [FiniteDimensional F V] :
    finrank F (Arrays F R W V) = finrank F ((R × W) →ₗ[F] V) := by
  unfold Arrays
  rw [Module.finrank_prod,Stack.charge,Stack.charge,Stack.charge,Module.finrank_prod,add_mul]

variable [FiniteDimensional F R] [FiniteDimensional F W] [FiniteDimensional F V]
    [Finite G] [DecidableEq F] {e : ℕ} {K Q : Type} [Group K] {R₀ : Q → Type}
    {fee : Q → ℕ} (j : G →* K) (hj : Function.Injective j)

def blockPlan {k : ℕ} (a : Basis (Fin k) F (R →ₗ[F] V)) (s : Passive.Seeds G)
    (first : Plan R₀ fee (labels (coverOf A.left) m.1.range n.1.range) (charge e m.1.range))
    (aff : Affine F K R₀ fee e) :
    Plan R₀ fee (blockLabels A u m n) (e * finrank F ((R × W) →ₗ[F] V)) := by
  by_cases h : checkFront u a s
  · have hz := (check_front_iff A u ho a s).mp h
    exact rename (stripPlan A (regular_law A u ho hz) m.1 n.1 m.2 n.2 e j hj first aff)
      (regular_labels A u hz m n).symm
  · have he := mt (check_front_iff A u ho a s).mpr h
    rw [← array_rank]
    exact rename (aff j hj (bothEquation A u ho he m n)) (both_fibre A u ho he m n)

end Cut

end Mixed
end GI.LogSquared.Positions
end

