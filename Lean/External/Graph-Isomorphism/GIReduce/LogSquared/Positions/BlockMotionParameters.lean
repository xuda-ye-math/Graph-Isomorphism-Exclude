module

public import GIReduce.LogSquared.Positions.BlockMotionColumn

@[expose] public section

/-!
# Exact shape tests for the transported source and target blocks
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
    (R : ArrayChart U P) (X Y : Submodule A Z)

def data : ArrayData P.D where
  c := R.copies
  e := P.d
  pivot _ := 0
  left i := R.chunk i X
  right i := R.chunk i Y
  stableL i := R.invariant i X
  stableR i := R.invariant i Y

abbrev parts (i : Fin P.n) := R.part i X

theorem parameters : Parameters P.D ((R.data X Y).profile (ZMod p))
    (QuotientGroup.mk' N) U.spaces (R.parts X) (R.parts Y) := by
  constructor
  · intro i g he
    let j := P.D.W.act i (QuotientGroup.mk' N g)
    have h : P.D.W.act i (QuotientGroup.mk' N g) = j := rfl
    refine ⟨R.multiplicity h,width h,(P.D.arrow i j _ h).toLinearEquiv.finrank_eq,?_⟩
    change R.rank i X = R.rank j Y
    change U.move (R.part i X) g = R.part j Y at he
    rw [← R.part_move h] at he
    have ht := congrArg (R.chunk j) he
    rw [R.part_read,R.part_read] at ht
    rw [R.rank_move h,rank,rank,ht]
  · intro i g hc hz
    let j := P.D.W.act i (QuotientGroup.mk' N g)
    have h : P.D.W.act i (QuotientGroup.mk' N g) = j := rfl
    have hj : R.rank j Y = 0 := hc.2.2.2.symm.trans hz
    have hx : R.rank j (U.move X g) = 0 := (R.rank_move h X).symm.trans hz
    change U.move (R.part i X) g = R.part j Y
    rw [← R.part_move h,R.part_zero _ _ hx,R.part_zero _ _ hj]

end ArrayChart

end Motion
end Blocks

end Mixed
end GI.LogSquared.Positions
end

