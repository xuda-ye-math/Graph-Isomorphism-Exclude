module

public import GIReduce.LogSquared.Positions.TreeDualChartService

@[expose] public section

/-!
# Count the stack comparisons on every reached target subspace
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

open GI.Service GI.Position.WreathAction
open GI.LogSquared.Coordinates GI.Vector.Coordinates GI.FiniteAlgebra Module
open GI.Position.Batches.Mixed
variable {G X ι : Type} [Group G] [Fintype X] [DecidableEq ι]
    {A : Layout G X ι} {w : ι → ℕ} {u p : ℕ} (D : Atlas A w u p)

namespace Chart

open Passive Passive.DualAxis
variable [DecidableEq X] {r : ℕ} (h : LinearLayout A w u r p)
open GI.FiniteAlgebra.Transport GI.LogSquared.Models
open scoped Stack
attribute [local instance] Atlas.rightModule Atlas.rightTower pointType ambientEq productEq
variable [Fintype ι] [Fact p.Prime]
    {F V : Type} [Field F] [Finite F] [Algebra (ZMod p) F]
    [AddCommGroup V] [Module F V] (M : LineModel A F V)
    {n : ℕ} (b : Basis (Fin n) F V) [DecidableEq F]

variable (main : CFSG) (c : CoverFacts) (f : PolarFacts)

variable [DecidableEq G] (s : List A.ambient) (x y : V)

local notation "solver₀" => heavyService D h M b main c f x
local notation "unit₀" => rowAllowance r (LinearLayout.mass A w) n (finrank (ZMod p) F)

def spaceCost (U W : Submodule F V) :=
  basesCost D h M b main c f (standardBasis b U) (standardBasis b W)

omit [DecidableEq G] in
theorem spaceCost_rows (U W : Submodule F V) (l m : List V) (hl : rowSpan F l = U)
    (hm : rowSpan F m = W) :
    spaceCost D h M b main c f U W =
      basesCost D h M b main c f (explicitBasis b U l hl) (explicitBasis b W m hm) := by
  rw [explicitBasis_eq,explicitBasis_eq]
  rfl

def stackSiteCost (t : D.subgroup s) (B J : Short A w u r) : ℕ :=
  ((liveBranches D h s B J).map fun q =>
    (((atSite D M h s x y t B J q).requests (solver₀ B)).map
      (spaceCost D h M b main c f (spaceAt D (D.context M) x B))).sum).sum

theorem stackSiteCost_bound (t : D.subgroup s) (B J : Short A w u r) :
    stackSiteCost D h M b main c f s x y t B J ≤
      productCost D M h s x y solver₀ t B J * unit₀ := by
  rw [stackSiteCost,productCost,← List.sum_map_mul_right]
  apply List.sum_le_sum
  intro q _
  refine (List.sum_le_length_nsmul _ (unit₀) ?_).trans_eq ?_
  · intro z hz
    obtain ⟨W,_,rfl⟩ := List.mem_map.mp hz
    exact basesCost_bound D h M b main c f _ _
  rw [smul_eq_mul,List.length_map]

end Chart

end Mixed
end GI.LogSquared.Positions
end

