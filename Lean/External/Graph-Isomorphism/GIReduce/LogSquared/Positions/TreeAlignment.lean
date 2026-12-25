module

public import GIReduce.LogSquared.Positions.TreePreliminary

@[expose] public section

/-!
# Every alignment is a right coset with the entire source stabilizer
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module
namespace Batch
variable {F V C S : Type} [Field F] [Group S] [AddCommGroup V] [Module F V]
    [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
    (R : Context F S V C) (U W : Submodule F V)

def fiber := {g | R.aligns U W g}

theorem fiber_mul {t : S} (ht : t ∈ fiber R U W) (g : S) :
    g*t ∈ fiber R U W ↔ g ∈ R.batchGroup ⊤ U := by
  have hh : (⟨t,Subgroup.mem_top t⟩ : (⊤ : Subgroup S)) ∈ R.alignSet ⊤ U W 1 := by
    change R.aligns U W (t*1)
    rwa [mul_one]
  have h := R.alignSet_iff ⊤ U W 1 hh ⟨g,Subgroup.mem_top _⟩
  change R.aligns U W (g*t*1) ↔ g ∈ R.batchGroup ⊤ U at h
  rwa [mul_one] at h

theorem fiber_coset {t : S} (ht : t ∈ fiber R U W) :
    fiber R U W = RightSet (R.batchGroup ⊤ U) t := by
  ext g
  have hh := fiber_mul R U W ht (g*t⁻¹)
  rw [inv_mul_cancel_right] at hh
  exact hh

theorem fiber_closed : TernaryClosed (fiber R U W) := by
  intro g h k hg hh hk
  have hc := fiber_coset R U W hh
  rw [hc] at hg hh hk ⊢
  exact rightSet_ternary _ _ hg hh hk

theorem source_group {s : List S} {t : S} (he : RightSet (listGroup s) t = fiber R U W) :
    listGroup s = R.batchGroup ⊤ U := by
  have ht : t ∈ fiber R U W := he ▸ mem_rightSet_self _ _
  ext g
  rw [← mul_mem_rightSet g t,he,fiber_mul R U W ht]

end Batch

end Mixed
end GI.LogSquared.Positions
end

