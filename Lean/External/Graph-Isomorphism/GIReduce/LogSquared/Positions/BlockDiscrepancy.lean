module

public import GIReduce.LogSquared.Positions.BlockEquivalence

@[expose] public section

/-!
# A matrix discrepancy becomes a nonzero scalar on the multiplicity space
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Blocks
open Module Matrix
variable {K : Type} [Field K] {c e : ℕ}
open GI.FiniteAlgebra
variable {f : MatrixLift K c e} (hf : intertwines f) (i : Fin e)

theorem diagonal_column (v : Fin c → K) (B : Arrays K e e) :
    (place i v * B).col i = B i i • v := by
  ext a
  simp [Matrix.mul_apply,place,mul_comm]

variable {g : MatrixLift K c e} (hg : intertwines g)

theorem scalar_discrepancy (B : Arrays K e e) (hb : ∀ M, f M = g M * B) :
    ∃ a : Kˣ, ∀ v, multiplicity hf i v = a.val • multiplicity hg i v := by
  have he (v : Fin c → K) :
      multiplicity hf i v = B i i • multiplicity hg i v := by
    change (f (place i v)).col i = _
    rw [hb,apply_place hg,diagonal_column]
  by_cases hn : B i i = 0
  · refine ⟨1,fun v => ?_⟩
    have hz : v = 0 := (multiplicity hf i).injective (by rw [he,hn,zero_smul,map_zero])
    rw [hz,map_zero,map_zero,smul_zero]
  exact ⟨Units.mk0 _ hn,he⟩

include hf hg in
theorem composite : intertwines (f.trans g) := by
  intro M A
  rw [LinearEquiv.trans_apply,hf,hg,LinearEquiv.trans_apply]

theorem composite_column (v : Fin c → K) :
    multiplicity (composite hf hg) i v = multiplicity hg i (multiplicity hf i v) := by
  change (g (f (place i v))).col i = _
  rw [apply_place hf,apply_place hg,col_place]

end Blocks

end Mixed
end GI.LogSquared.Positions
end

