module

public import GIReduce.LogSquared.Positions.BlockColumns

@[expose] public section

/-!
# Cyclic embeddability bounds the rank of the common column space
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Blocks
open Module Matrix
variable {K : Type} [Field K] {c e : ℕ}
variable {U : Submodule K (Arrays K c e)} (h : Invariant U) (i : Fin e)

def unpack : U ≃ₗ[K] (Fin e → columns U i) where
  toFun M j := ⟨M.val.col j,(array_iff h i _).mp M.property j⟩
  invFun v := ⟨Matrix.of (fun a j => (v j).val a),(array_iff h i _).mpr
    (fun j => (v j).property)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

include h in
theorem column_dimension : finrank K U = e * finrank K (columns U i) := by
  rw [(unpack h i).finrank_eq,Module.finrank_pi_fintype]
  simp

def cyclicImage {d : ℕ} (v : Arrays K d e) : Arrays K e e →ₗ[K] Arrays K d e where
  toFun a := v*a
  map_add' _ _ := Matrix.mul_add _ _ _
  map_smul' _ _ := Matrix.mul_smul _ _ _

def Embeds (U : Submodule K (Arrays K c e)) :=
  ∃ (d : ℕ) (v : Arrays K d e) (f : U →ₗ[K] Arrays K d e),
    Function.Injective f ∧ ∀ y, ∃ a : Arrays K e e, v*a = f y

include h in
theorem column_rank (he : Embeds U) : finrank K (columns U i) ≤ e := by
  obtain ⟨d,v,f,hf,hm⟩ := he
  have hl : f.range ≤ (cyclicImage v).range := by
    rintro _ ⟨x,rfl⟩
    exact hm x
  have ht := (Submodule.finrank_mono hl).trans (LinearMap.finrank_range_le _)
  have hh : finrank K (Arrays K e e) = e*e := by simp [Arrays,Module.finrank_matrix]
  rw [LinearMap.finrank_range_of_inj hf,column_dimension h i,hh] at ht
  exact Nat.le_of_mul_le_mul_left ht (Nat.zero_le i.val |>.trans_lt i.isLt)

end Blocks

end Mixed
end GI.LogSquared.Positions
end

