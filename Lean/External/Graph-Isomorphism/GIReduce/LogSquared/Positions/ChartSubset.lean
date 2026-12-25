module

public import GIReduce.LogSquared.Positions.ChartRoster

@[expose] public section

/-!
# Solve the outer matching by subset intersections on the light names
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Service GI.Position GI.Position.Batches GI.Position.WreathAction

open GI.LogSquared.Coordinates GI.Vector.Coordinates GI.FiniteAlgebra Module
open GI.Position.Batches.Mixed
variable {G X ι : Type} [Group G] [Fintype X] [DecidableEq ι]
    {A : Layout G X ι} {w : ι → ℕ} {u p : ℕ} (D : Atlas A w u p)

namespace Chart
variable [DecidableEq X] {S : Type} [Group S] (η : S →* D.lifted.ambient)

variable (fixedNames : ∀ g, ∀ x : Heavy A w u, (η g).val.outer x.val = x.val)

variable {F V C : Type} [Field F] [AddCommGroup V] [Module F V]
    [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
    (R : Context F D.lifted.ambient V C) {r : ℕ}

variable (x y : V) (E : Choices D R x) (z : D.lifted.ambient)

open GI.Tables GI.Position.Batches.Coupling GI.FiniteAlgebra.Transport
variable (s : List S) (hs : listGroup s = ⊤)
    (cells : Tables.Subset.Cells S (Short A w u r)) (f : ∀ q : Pair S, q.Reply)

def outer (r : ℕ) : Tables.Subset.Solver (permute D η r) :=
  let d : Tables.Subset.Domain (Light A w u) :=
    ⟨lightOrder D,suborder_distinct D _,suborder_full D _⟩
  let ρ := RightAction.ofPerm (positionImage (light D η) (MonoidHom.id S))
  (Tables.Subset.subsets ρ d s hs).restrict s _ (permute D η r) (fun _ _ => rfl) hs

include fixedNames in
theorem outer_exact (hc : Tables.Subset.meaning cells = grid D η R x y E z r) :
    answers (((outer D η s hs r).run cells).run f) =
      Matches (permute D η r) (grid D η R x y E z r) := by
  have he := (compatible D η fixedNames R x y E z r).ternary
  rw [← hc] at he ⊢
  exact (outer D η s hs r).exact cells he f

theorem outer_count (hu : Fintype.card X ≤ u) :
    (((outer D η s hs r).run cells).requests f).length ≤ 2^(20*u+7) := by
  refine ((outer D η s hs r).count cells f).trans ?_
  change 2^(20*Fintype.card (Light A w u)+7) ≤ _
  exact Nat.pow_le_pow_right (by decide)
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (card_light hu)) _)

theorem outer_short :
    GI.Position.BudgetTest.Short (((outer D η s hs r).run cells).run f) :=
  (outer D η s hs r).short cells f

end Chart

end Mixed
end GI.LogSquared.Positions
end

