module

public import GIReduce.LogSquared.Positions.TreePassivePull

@[expose] public section

/-!
# Generators of the residual kernel on each adaptive row
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open Subgroup Batch
variable {S I X Y : Type} [Group S] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] {T : I → Type} [∀ i, Group (T i)]
    (A : Named S I) (ρ : RightAction S Y) (f : ∀ i, S →* T i)

open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module

open GI.Service
variable [DecidableEq S] [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)]
    (D : Service.Domain S X) (s : List S) (hs : listGroup s = ⊤)

variable [Fintype I] [DecidableEq I] (B : Finset I)

variable (h : Labels A ρ.toPerm f)
    {F V C : Type} [Field F] [AddCommGroup V] [Module F V]
    [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
    (R : Context F S V C) {n : ℕ} (b : Basis (Fin n) F V) [DecidableEq F]

open GI.LogSquared.Coordinates Discrepancy
variable (u : I → ℕ) (hu : ∀ i, Nat.card (T i) ≤ 2^u i)
variable (x y : V) (t k : ℕ) (i : Batch.Index A B t k)
    (ht : Through A f) (w : I → ℕ) (hw : ∀ j, Periods (T j) (2^w j))

include ht in
def fixedRow (g : corrected A ρ.toPerm f h B R) : rowLabels A ρ.toPerm f h B R x t k i :=
  ⟨⟨g.val,Batch.included R _ x g.property⟩,
    kernel_fixes A ρ.toPerm f h B R x t k ht _ g.property i⟩

include hs hu ht in
def rowResidual := residualList (corrected A ρ.toPerm f h B R)
  (rowProjection A ρ.toPerm f h B R x t k i).rangeRestrict (fixedRow A ρ f B h R x t k i ht)
  _ (output A ρ f D s hs B h R b u hu).1.generated

include hs hu ht in
theorem rowResidual_eq : listGroup (rowResidual A ρ f D s hs B h R b u hu x t k i ht) =
    rowKernel A ρ.toPerm f h B R x t k i := by
  apply residual_group _ (rowInclusion A ρ.toPerm f h B R x t k i)
  · exact (source A ρ.toPerm f h B R x).subtype_injective.comp
      (rowLabels A ρ.toPerm f h B R x t k i).subtype_injective
  · exact fun _ => rfl

include hs hu ht in
theorem rowResidual_count : (rowResidual A ρ f D s hs B h R b u hu x t k i ht).length ≤ Fintype.card X ^ 2 := by
  rw [rowResidual,residual_length]
  exact (output A ρ f D s hs B h R b u hu).2.2

def rowPeriod := 2^(2 * ∑ j ∈ B, w j)

omit [Fintype Y] [DecidableEq Y] [Fintype I] [DecidableEq S] [DecidableEq F] [∀ j, DecidableEq (T j)] in
include hu hw in
theorem rowBounds [Finite S] :
    Blocks.Sections.Bounds (rowKernel A ρ.toPerm f h B R x t k i) (cap B u) (rowPeriod B w) :=
  image_bounds A ρ.toPerm f h B R x t k i u w (fun j _ => hu j) (fun j _ => hw j)

end Passive

end Mixed
end GI.LogSquared.Positions
end

