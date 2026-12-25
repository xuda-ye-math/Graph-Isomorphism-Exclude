module

public import GIReduce.LogSquared.Positions.BlockMotionSizes

@[expose] public section

/-!
# The column dimension is invariant under exact transport and detects a zero part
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
    (R : ArrayChart U P) {i j : Fin P.n} {g : G}
    (h : P.D.W.act i (QuotientGroup.mk' N g) = j) (X : Submodule A Z)

def rank (i : Fin P.n) (X : Submodule A Z) :=
  finrank (P.D.K i) (columns (R.chunk i X) 0)

theorem chunk_dimension (i : Fin P.n) :
    finrank (P.D.K i) (R.chunk i X) = P.d i * R.rank i X :=
  column_dimension (R.invariant i X) 0

include h in
theorem rank_move : R.rank i X = R.rank j (U.move X g) := by
  let f := R.cross i j g
  have hf : Set.BijOn f (R.chunk i X : Set (R.Block i))
      (R.chunk j (U.move X g) : Set (R.Block j)) := by
    rw [R.chunk_move h X]
    exact ⟨Set.mapsTo_image _ _,(R.cross_inj h).injOn,Set.surjOn_image _ _⟩
  let e : R.chunk i X ≃ R.chunk j (U.move X g) := hf.equiv f
  have he := equal_rank (P.D.arrow i j _ h).toEquiv e
  rw [R.chunk_dimension,R.chunk_dimension,width h] at he
  exact Nat.eq_of_mul_eq_mul_left (NeZero.pos _) he

theorem part_zero (i : Fin P.n) (hz : R.rank i X = 0) : R.part i X = ⊥ := by
  have hd := (zero_columns (R.invariant i X) 0).mp hz
  apply eq_bot_iff.mpr
  rintro _ ⟨x,hx,rfl⟩
  have he : x = 0 := (show R.chunk i X ≤ ⊥ from hd.le) hx
  rw [he,put,Pi.single_zero,map_zero]
  exact Submodule.zero_mem _

end ArrayChart

end Motion
end Blocks

end Mixed
end GI.LogSquared.Positions
end

