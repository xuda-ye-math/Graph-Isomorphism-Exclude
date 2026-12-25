module

public import GIReduce.LogSquared.Positions.BlockRadical

@[expose] public section

/-!
# The actual layers are killed by the radical and their dimensions telescope
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Blocks
open Module
variable (A V : Type) [Ring A] [AddCommGroup V] [Module A V]

def layer (j : ℕ) := (stage A V j).map (stage A V (j+1)).mkQ

theorem layer_killed (j : ℕ) :
    Ring.jacobson A • layer A V j = ⊥ := by
  rw [layer,← Submodule.map_smul'',← stage_next]
  apply eq_bot_iff.mpr
  rintro _ ⟨x,hx,rfl⟩
  exact (Submodule.Quotient.mk_eq_zero _).mpr hx

variable (k : Type) [Field k] [Algebra k A] [Module k V] [IsScalarTower k A V]
    [FiniteDimensional k V]

def depthDim (j : ℕ) := finrank k ((stage A V j).restrictScalars k)
def gradeDim (j : ℕ) := finrank k ((layer A V j).restrictScalars k)

theorem grade_step (j : ℕ) : gradeDim A V k j + depthDim A V k (j+1) = depthDim A V k j := by
  let P := (stage A V j).restrictScalars k
  let f := (stage A V (j+1)).mkQ.restrictScalars k
  have hh := (f.domRestrict P).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict] at hh
  have he : f.ker = (stage A V (j+1)).restrictScalars k := by
    unfold f
    rw [LinearMap.ker_restrictScalars,Submodule.ker_mkQ]
  have hl : f.ker ≤ P := he.le.trans ((Submodule.restrictScalars_le k).mpr (decreasing A V j))
  rw [gradeDim,layer,Submodule.restrictScalars_map]
  change finrank k (P.map f) + finrank k (f.ker.submoduleOf P) = _ at hh
  rw [(Submodule.submoduleOfEquivOfLe hl).finrank_eq] at hh
  rw [he] at hh
  exact hh

theorem grade_sum (n : ℕ) :
    (∑ j ∈ Finset.range n, gradeDim A V k j) + depthDim A V k n = finrank k V := by
  induction n with
  | zero => rw [depthDim,stage_zero,Submodule.restrictScalars_top]; simp
  | succ n ih => rw [Finset.sum_range_succ,add_assoc,grade_step,ih]

theorem grade_all [Module.Finite k A] :
    (∑ j ∈ Finset.range (finrank k A), gradeDim A V k j) = finrank k V := by
  have h := grade_sum A V k (finrank k A)
  rw [depthDim,stage_end A V k,Submodule.restrictScalars_bot] at h
  simpa using h

end Blocks

end Mixed
end GI.LogSquared.Positions
end

