module

public import GIReduce.LogSquared.Positions.BlockMotionEncoding

@[expose] public section

/-!
# A local comparison with the transported target in the source coordinates
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Blocks
namespace Motion

open Module
namespace ArrayChart
variable {p : ℕ} [Fact p.Prime] {A G : Type} [Ring A] [Group G]
    {N : Subgroup G} [N.Normal]
    {Z : Type} [AddCommGroup Z] [Module A Z] [Module (ZMod p) Z]
    {U : Sections.Cover A (ZMod p) G Z} {P : Presentation p U.twist N}
    (R : ArrayChart U P) (X Y : Submodule A Z)
    (i : Fin P.n) (he : R.rank i Y = R.rank i X)

def comparison (he : R.rank i Y = R.rank i X) :
    Comparison (P.D.K i) (P.localGroup i) (R.copies i) (P.d i) (R.rank i X) where
  T := R.twisted i
  correction := (R.correction i).some
  pivot := 0
  source := R.chunk i X
  target := R.chunk i Y
  stable := R.invariant i X
  stable' := R.invariant i Y
  first := finBasis _ _
  last := finBasisOfFinrankEq _ _ he

theorem encoded_move (g : P.localGroup i) :
    R.encode i ⟨_,(R.comparison X Y i he).T.stable_map g
      (R.comparison X Y i he).stable⟩ = U.move (R.part i X) g.val := by
  have h := (P.locked i g).choose
  rw [← R.part_move h]
  apply congrArg (R.encode i)
  apply Subtype.ext
  apply SetLike.coe_injective
  exact (R.chunk_move h X).symm

theorem encoded_target {g : G} {j : Fin P.n}
    (h : P.D.W.act j (QuotientGroup.mk' N g) = i)
    (ht : R.rank i (U.move Y g) = R.rank i X) :
    R.encode i ⟨_,(R.comparison X (U.move Y g) i ht).stable'⟩ =
      U.move (R.part j Y) g := R.part_move h Y

end ArrayChart

end Motion
end Blocks

end Mixed
end GI.LogSquared.Positions
end

