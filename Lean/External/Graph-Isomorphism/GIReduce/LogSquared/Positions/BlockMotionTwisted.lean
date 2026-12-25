module

public import GIReduce.LogSquared.Positions.BlockMotionLinear
public import GIReduce.LogSquared.Positions.BlockMotionActual

@[expose] public section

/-!
# The actual projective matrix action over a locked factor
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Blocks
namespace Motion

namespace ArrayChart
variable {p : ℕ} [Fact p.Prime] {A G : Type} [Ring A] [Group G]
    {N : Subgroup G} [N.Normal]
    {Z : Type} [AddCommGroup Z] [Module A Z] [Module (ZMod p) Z]
    {U : Sections.Cover A (ZMod p) G Z} {P : Presentation p U.twist N}
    (R : ArrayChart U P) (i : Fin P.n)

theorem local_read (g : P.localGroup i) (z : Z) :
    R.localLinear i g (R.coord z i) = R.coord (U.act g.val z) i :=
  R.cross_read (P.locked i g).choose z

def twisted : Twisted (P.D.K i) (P.localGroup i) (R.copies i) (P.d i) where
  act := R.localLinear i
  twist := P.rightTwist i
  scalars := P.right_scalar i
  transported g x B := R.cross_mul (P.locked i g).choose x B
  product g h := by
    obtain ⟨u,hu⟩ := U.unit g.val h.val
    refine ⟨P.coefficient i u.val,fun x => ?_⟩
    have e := hu (R.put i x)
    rw [← R.at_put i x,R.local_read i (g*h),R.local_read i g,R.local_read i h,
      Subgroup.coe_mul,e,R.right]

theorem correction : Nonempty (R.twisted i).Correction :=
  (R.twisted i).exists_correction 0

end ArrayChart

end Motion
end Blocks

end Mixed
end GI.LogSquared.Positions
end

