module

public import GIReduce.LogSquared.Positions.BlockMotionSingle

@[expose] public section

/-!
# The exact ring isomorphism between a pair of transported factors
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
include h in
theorem entry (z : ProductRing K d) :
    σ g (Pi.single i (z i)) j = σ g z j := by
  rw [isolate L h,Pi.single_eq_same]

def factor (L : Law σ N) (h : (through K d L).Hits i j (QuotientGroup.mk' N g)) :
    Matrix (Fin (d i)) (Fin (d i)) (K i) ≃+* Matrix (Fin (d j)) (Fin (d j)) (K j) where
  toFun x := σ g (Pi.single i x) j
  invFun y := (σ g).symm (Pi.single j y) i
  left_inv x := by
    dsimp only
    rw [← isolate L h,RingEquiv.symm_apply_apply,Pi.single_eq_same,Pi.single_eq_same]
  right_inv y := by
    dsimp only
    rw [entry L h,RingEquiv.apply_symm_apply,Pi.single_eq_same]
  map_add' x y := by rw [Pi.single_add,map_add,Pi.add_apply]
  map_mul' x y := by rw [Pi.single_mul,map_mul,Pi.mul_apply]

include h in
theorem factor_apply (z : ProductRing K d) :
    factor L h (z i) = σ g z j := entry L h z

include h in
theorem factor_scalar (x : K i) :
    factor L h (Matrix.scalar _ x) = Matrix.scalar _ (h.arrow x) := by
  change σ g (Pi.single i (Matrix.scalar _ x)) j = _
  rw [scalar_sent L h,Pi.single_eq_same]

end Motion
end Blocks

end Mixed
end GI.LogSquared.Positions
end

