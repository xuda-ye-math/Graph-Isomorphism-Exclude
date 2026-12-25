module

public import Isomorphism.LogSquared.ModelRAM.Tests

@[expose] public section

/-! # The exact matrix rows of the general and special linear tables -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.ModelPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.Quartic
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open Matrix
open scoped MatrixGroups

variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I] {k : ℕ}

def unlabel (e : Fin k ≃ I) (g : GL I F) : Matrix (Fin k) (Fin k) F :=
  (Matrix.reindex e e).symm g.val

omit [DecidableEq F] in
theorem unlabel_injective (e : Fin k ≃ I) :
    Function.Injective (unlabel (F := F) e) :=
  fun _ _ h => Units.ext ((Matrix.reindex e e).symm.injective h)

theorem general_rows (s : CoverTable F) (e : Fin k ≃ I) :
    (ambient s e).rows.map (unlabel e) =
      ((arrays s.rows k).filter fun A => decide (A.det ≠ 0)).dedup := by
  unfold ambient gather
  dsimp only
  rw [← List.dedup_map_of_injective (unlabel_injective e),
    List.filterMap_map,List.map_filterMap,← List.filterMap_eq_filter]
  apply congrArg List.dedup
  apply List.filterMap_congr
  intro x _
  simp only [Function.comp_apply,asUnit,Matrix.det_reindex_self,Option.guard,
    decide_eq_true_eq]
  split
  · simp only [Option.map_some,unlabel,GeneralLinearGroup.val_mkOfDetNeZero,
      Equiv.symm_apply_apply]
  · rfl

theorem special_rows (s : CoverTable F) (k : ℕ) :
    (special s k).rows.map (fun g => g.val) =
      ((arrays s.rows k).filter fun A => decide (A.det = 1)).dedup := by
  unfold special gather
  dsimp only
  have hinj : Function.Injective (fun g : SL(k,F) => g.val) := fun _ _ h => Subtype.ext h
  rw [← List.dedup_map_of_injective hinj,
    List.map_filterMap,← List.filterMap_eq_filter]
  apply congrArg List.dedup
  apply List.filterMap_congr
  intro x _
  simp only [asSpecial,Option.guard,decide_eq_true_eq]
  split <;> rfl

end GI.LogSquared.Wide.Wire.ModelPlay
end
