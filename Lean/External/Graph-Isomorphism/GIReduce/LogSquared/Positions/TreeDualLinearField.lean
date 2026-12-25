module

public import GIReduce.LogSquared.Positions.TreeDualDiagonal

@[expose] public section

/-!
# Count projective linear outer classes in the field size alone
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
namespace DualAxis
open GI.Vector.Source GI.Linear GI.RadicalFree Subgroup
open GI.Abelian.Heavy.Normalizer
open scoped GI.Linear

open GI.Height.OuterBudget.Projective GI.Simple Matrix Matrix.SpecialLinearGroup
open scoped MatrixGroups
variable {n : ℕ} {F : Type} [Field F] [Finite F]

theorem project_size :
    Nat.card (project n F).range ≤ Nat.card F * Nat.card F := by
  obtain ⟨z,hz⟩ := OuterOrder.field_generator F
  have hi : (fieldMap n F).ker.index ≤ Nat.card F := by
    rw [index_ker]
    exact Nat.card_le_card_of_injective (fun a : (fieldMap n F).range => a.val z)
      (fun _ _ h => Subtype.ext (hz h))
  refine (OuterOrder.card_stage (project n F) (fieldMap n F).ker).trans (Nat.mul_le_mul hi ?_)
  apply OuterOrder.card_range _ (fun a r => ∃ g : GL (Fin (n+3)) F,
    glConj g = a.val.val ∧ (GeneralLinearGroup.det g).val = r)
  · intro a
    obtain ⟨g,hg⟩ := kernel_matrix a.val a.property
    exact ⟨_,g,hg,rfl⟩
  rintro a b _ ⟨g,hg,rfl⟩ ⟨k,hk,he⟩
  change QuotientGroup.mk' (GI.Simple.inner PSL(n+3,F)) a.val.val =
    QuotientGroup.mk' (GI.Simple.inner PSL(n+3,F)) b.val.val
  rw [← hg,← hk]
  exact equal_det (Units.ext he.symm)

theorem linear_field :
    Nat.card (Outer PSL(n+3,F)) ≤ Nat.card F ^ 3 := by
  let g (x : Bool × (project n F).range) :=
    if x.1 then x.2.val * twist n F else x.2.val
  have hg : Function.Surjective g := by
    intro x
    obtain ⟨e,h|h⟩ := outer_cases x
    · exact ⟨(false,(project n F).rangeRestrict e),h.symm⟩
    · exact ⟨(true,(project n F).rangeRestrict e),h.symm⟩
  refine (Nat.card_le_card_of_surjective g hg).trans ?_
  rw [Nat.card_prod,show Nat.card Bool = 2 by simp, pow_succ',sq]
  exact Nat.mul_le_mul Finite.one_lt_card project_size

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

