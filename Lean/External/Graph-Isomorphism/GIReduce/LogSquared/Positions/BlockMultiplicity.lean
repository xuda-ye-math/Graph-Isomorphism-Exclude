module

public import GIReduce.LogSquared.Positions.BlockTwist

@[expose] public section

/-!
# A corrected matrix lift is a single linear automorphism on all columns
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

include hf in
theorem symm_intertwines : intertwines f.symm := by
  intro M A
  apply f.injective
  rw [f.apply_symm_apply,hf,f.apply_symm_apply]

def extract (i : Fin e) (f : MatrixLift K c e) : (Fin c → K) →ₗ[K] (Fin c → K) where
  toFun v := (f (place i v)).col i
  map_add' x y := by simp only [map_add]; rfl
  map_smul' r x := by simp only [map_smul]; rfl

include hf in
theorem extract_col (M : Arrays K c e) (j : Fin e) :
    extract i f (M.col j) = (f M).col j := by
  change (f (place i (M.col j))).col i = _
  rw [place_col,hf,← place_col,col_place]

def multiplicity : (Fin c → K) ≃ₗ[K] (Fin c → K) where
  toLinearMap := extract i f
  invFun := extract i f.symm
  left_inv v := by
    change extract i f.symm ((f (place i v)).col i) = _
    rw [extract_col (symm_intertwines hf),f.symm_apply_apply,col_place]
  right_inv v := by
    change extract i f ((f.symm (place i v)).col i) = _
    rw [extract_col hf,f.apply_symm_apply,col_place]

theorem apply_column (M : Arrays K c e) (j : Fin e) :
    multiplicity hf i (M.col j) = (f M).col j := extract_col hf i M j

theorem apply_place (v : Fin c → K) :
    f (place i v) = place i (multiplicity hf i v) := by
  have he := hf (place i v) (single i i (1 : K))
  rw [← place_col,col_place,← place_col] at he
  exact he

end Blocks

end Mixed
end GI.LogSquared.Positions
end

