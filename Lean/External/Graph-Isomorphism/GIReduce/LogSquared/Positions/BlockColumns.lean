module

public import GIReduce.LogSquared.Positions.BlockEvaluation

@[expose] public section

/-!
# Matrix units recover the full submodule from one column space
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Blocks
open Module Matrix
variable {K : Type} [Field K] {c e : ℕ}

abbrev Arrays (K : Type) (c e : ℕ) := Matrix (Fin c) (Fin e) K

def place (i : Fin e) : (Fin c → K) →ₗ[K] Arrays K c e where
  toFun v := Matrix.of (fun a j => if j = i then v a else 0)
  map_add' v w := by
    ext a j
    by_cases h : j = i <;> simp [h]
  map_smul' r v := by
    ext a j
    by_cases h : j = i <;> simp [h]

theorem col_place (i : Fin e) (v : Fin c → K) : (place i v).col i = v := by
  ext a
  simp [place]

theorem place_col (i j : Fin e) (M : Arrays K c e) :
    place i (M.col j) = M * single j i (1 : K) := by
  ext a b
  by_cases h : b = i
  · subst b
    rw [mul_single_apply_same]
    simp [place]
  rw [mul_single_apply_of_ne _ _ _ _ _ h]
  simp [place,h]

def Invariant (U : Submodule K (Arrays K c e)) :=
  ∀ M ∈ U, ∀ A : Arrays K e e, M*A ∈ U

def columns (U : Submodule K (Arrays K c e)) (i : Fin e) := U.comap (place i)

variable {U : Submodule K (Arrays K c e)} (h : Invariant U) (i : Fin e)

include h in
theorem array_iff (M : Arrays K c e) : M ∈ U ↔ ∀ j, M.col j ∈ columns U i := by
  constructor
  · intro hm j
    change place i (M.col j) ∈ U
    rw [place_col]
    exact h M hm _
  · intro hh
    have he : M = ∑ j, place j (M.col j) := by
      ext a b
      simp [Matrix.sum_apply,place]
    rw [he]
    apply U.sum_mem
    intro j _
    have hm : place i (M.col j) ∈ U := hh j
    simpa only [← place_col,col_place] using h _ hm (single i j 1)

end Blocks

end Mixed
end GI.LogSquared.Positions
end

