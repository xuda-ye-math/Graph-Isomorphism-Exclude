module

public import GIReduce.LogSquared.Positions.TreeDualTraceComparison
public import GIReduce.LogSquared.Positions.TreeRoute

@[expose] public section

/-!
# Use the original faithful chart for every heavy coordinate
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

def heavyLocal : Local (component D) where
  E i := (D.chart (A.color i.val)).F
  V i := space D (A.color i.val)
  act i := Movement.right (linear D (A.color i.val))
  central i g hfix := by
    have he : linear D (A.color i.val) g⁻¹ = 1 := LinearEquiv.ext hfix
    have hg := inv_eq_one.mp (faithful D _ (he.trans (map_one _).symm))
    exact hg.symm ▸ (Subgroup.center _).one_mem

omit [DecidableEq X] in
theorem heavyLocal_faithful (i : Heavy A w u) :
    Function.Injective (Test.matrix ((heavyLocal D).act i)) := by
  rw [← MonoidHom.ker_eq_bot_iff,Test.matrix_ker]
  exact Movement.right_kernel _ (faithful D (A.color i.val))

theorem heavyLocal_bits (i : Heavy A w u) :
    (heavyLocal D).bits i = w (A.color i.val) :=
  product_width D i

omit [DecidableEq X] in
include h in
theorem chart_count : Fintype.card (Heavy A w u) + 1 ≤ 2^r := by
  refine le_trans ?_ ((Nat.le_pow_clog (by decide : 1 < 2) (u+2)).trans
    (Nat.pow_le_pow_right (by decide) h.cutoff))
  exact Nat.add_le_add ((Fintype.card_subtype_le _).trans h.slots) (by decide)

end Chart

end Mixed
end GI.LogSquared.Positions
end

