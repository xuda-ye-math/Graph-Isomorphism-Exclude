module

public import GIReduce.LogSquared.Positions.TreeCutAxisService

@[expose] public section

/-!
# One ordinary line query and scalar correction solve a vector comparison
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Cut
open Module GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open Blocks.Sections GI.Service GI.LogSquared.Classical.Natural
variable {p : ℕ} [Fact p.Prime] {G P V : Type} [Group G] [DecidableEq G]
    [Fintype P] [DecidableEq P] [AddCommGroup V] [Module (ZMod p) V] [FiniteDimensional (ZMod p) V]
    (ρ : LinearRight (ZMod p) G V) (v w : V)
    (D : Domain G P) (a : Coordinates (ZMod p) V)

variable {Q : Type} {R : Q → Type} {fee : Q → ℕ}

def vectorPlan (line : Plan R fee (axes ρ v w) (charge 1 (rowSpan (ZMod p) [v]))) :
    Plan R fee {g | ρ.act g v = w} (finrank (ZMod p) V) := by
  have bound : charge 1 (rowSpan (ZMod p) [v]) + 0 ≤ finrank (ZMod p) V := by
    rw [charge,one_mul,add_zero]
    exact (Nat.mul_le_mul_right _ (axis_rank (ZMod p) v)).trans (one_mul _).le
  letI := Finite.of_injective _ D.faithful
  refine widen (sequence (needed_axis ρ v w) line ?_) bound
  intro c hc
  have needed : ∀ g, ρ.vectors.act v g = w → g ∈ c.solutions := by
    intro g hg
    rw [hc]
    exact needed_axis ρ v w hg
  exact ⟨.done (Tail.restore c ρ.vectors v w needed (solvedAxis ρ v w c hc D a)),
    fun _ => le_rfl⟩

variable {K : Type} [Group K] (j : G →* K) (hj : Function.Injective j)
    (hs : InnerIrreducible (projective (genuine ρ)) (MonoidHom.id G))

def simpleVector (leaf : Simple (ZMod p) K R fee 1) :
    Plan R fee {g | ρ.act g v = w} (finrank (ZMod p) V) := by
  letI := Finite.of_injective _ D.faithful
  exact vectorPlan ρ v w D a (leaf j hj (genuine ρ) hs (rowSpan (ZMod p) [v])
    (rowSpan (ZMod p) [w]))

end Cut

end Mixed
end GI.LogSquared.Positions
end

