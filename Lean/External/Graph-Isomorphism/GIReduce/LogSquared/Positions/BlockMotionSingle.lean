module

public import GIReduce.LogSquared.Positions.BlockMotionArrows

@[expose] public section

/-!
# Exact movement of scalar blocks and single-factor matrices
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Blocks
namespace Motion

variable {I : Type} {K : I → Type} [∀ i, Field (K i)] {d : I → ℕ}
    [∀ i, NeZero (d i)]
    [DecidableEq I] {G : Type} [Group G]
    {σ : G → ProductRing K d ≃+* ProductRing K d}
    {N : Subgroup G} [N.Normal] (L : Law σ N)
    {i j : I} {g : G} (h : (through K d L).Hits i j (QuotientGroup.mk' N g))

omit [∀ i, NeZero (d i)] in
theorem scalar_single (x : K i) :
    scalars K d (Pi.single i x) = Pi.single i (Matrix.scalar _ x) := by
  funext l
  change Matrix.scalar _ (Pi.single i x l) = _
  by_cases he : l = i
  · subst l
    rw [Pi.single_eq_same,Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne he,Pi.single_eq_of_ne he,map_zero]

include h

theorem scalar_sent (x : K i) :
    σ g (Pi.single i (Matrix.scalar _ x)) = Pi.single j (Matrix.scalar _ (h.arrow x)) := by
  rw [← scalar_single,← through_apply K d L,← scalar_single]
  apply congrArg (scalars K d)
  funext l
  by_cases he : l = j
  · subst l
    rw [Pi.single_eq_same]
    rfl
  have a := (through K d L).action.inv_act l (QuotientGroup.mk' N g)
  have b := FieldAction.hit_iff.mp a
  have ne : (through K d L).action.act l (QuotientGroup.mk' N g)⁻¹ ≠ i := by
    intro e
    rw [e] at b
    exact he (b.target h)
  rw [← b.read,Pi.single_eq_of_ne ne,Pi.single_zero,map_zero,Pi.zero_apply,
    Pi.single_eq_of_ne he]

theorem mask_sent : σ g (Pi.single i 1) = Pi.single j 1 := by
  simpa only [map_one] using scalar_sent L h 1

theorem isolate (z : ProductRing K d) :
    σ g (Pi.single i (z i)) = Pi.single j (σ g z j) := by
  have eq (l : I) (y : ProductRing K d) : Pi.single l (y l) = Pi.single l 1 * y := by
    rw [← Pi.single_mul_left,one_mul]
  rw [eq i,eq j,map_mul,mask_sent L h]

end Motion
end Blocks

end Mixed
end GI.LogSquared.Positions
end

