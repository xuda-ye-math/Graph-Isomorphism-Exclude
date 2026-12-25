module

public import GITheory.Auxiliary.SingleExponential.Operators.Images
public import GIReduce.Auxiliary.SingleExponential.Rectangle.Images
public import GIReduce.Vector.Execution.Products
public import GIReduce.Algebra.Finite.RowSpace

@[expose] public section

/-!
# A basis from the omitted generators

Adjoin the action matrices of the displayed generators to the image
of the left coefficient basis. Closure under products also recovers
all inverses, since every row operator acts on a finite set.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Operators

open GI.FiniteAlgebra GI.Position.Batches Module MulOpposite

variable {K G C V : Type*} [Field K] [Group G] [Ring C] [Algebra K C]
    [AddCommGroup V] [Module K V]
variable {B : Coefficients K G C} (P : Anchor B V)
open GI.Auxiliary.Projection GI.Auxiliary.Common

variable {k : Type*} [Field k] [Algebra k K] [Module k V] [IsScalarTower k K V]
variable [Algebra k C] [IsScalarTower k K C]

namespace Anchor

variable {H : Subgroup G} (h : H ≤ B.σ.ker) {m n : ℕ}
    (c : Basis (Fin m) k Cᵐᵒᵖ) (b : Basis (Fin n) k V) (l : List H)

def start := Rectangle.imageRows (actionOver k P.pre) c ++ l.map (P.ρ.over k h)

theorem start_le (D : Submodule k (RowEnd k V)) :
    rowSpan k (P.start h c l) ≤ D ↔
      (actionOver k P.pre).range.toSubmodule ≤ D ∧ ∀ a ∈ l, P.ρ.over k h a ∈ D := by
  rw [start,Transport.rowSpan_append,Rectangle.image_span,sup_le_iff]
  refine and_congr_right fun _ => ⟨fun u a ha => u (row_mem (List.mem_map.mpr ⟨a,ha,rfl⟩)),?_⟩
  intro hg
  apply Submodule.span_le.mpr
  intro a ha
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp ha
  exact hg t ht

variable (top : listGroup l = ⊤) [Finite V] [DecidableEq k]

def omittedRows := Products.close (rowEndBasis b) (P.start h c l)

include top in
theorem omitted_span :
    rowSpan k (P.omittedRows h c b l) = (algebraOver k (P.omitted h)).toSubmodule := by
  apply Products.correct
  · rw [P.start_le]
    constructor
    · rw [← over_range]
      rintro _ ⟨_,⟨a,rfl⟩,rfl⟩
      exact ⟨_,P.pre_mem h a,rfl⟩
    exact fun a _ => ⟨_,P.rows_mem h a,rfl⟩
  · exact Submodule.mul_le.mpr fun _ ha _ hb => (algebraOver k (P.omitted h)).mul_mem ha hb
  intro D he hm
  obtain ⟨hc,hg⟩ := (P.start_le h c l D).mp he
  let E := D.toSubalgebra (hc (actionOver k P.pre).range.one_mem)
    fun _ _ ha hb => hm (Submodule.mul_mem_mul ha hb)
  have _ := row_finite k V
  have all (a : H) : ((P.ρ.over k h).toHomUnits a).val ∈ E := by
    have ht : a ∈ listGroup l := by rw [top]; trivial
    induction ht using Subgroup.closure_induction with
    | mem a ha => exact hg a ha
    | one => rw [map_one,Units.val_one]; exact E.one_mem
    | mul _ _ _ _ u v => rw [map_mul,Units.val_mul]; exact E.mul_mem u v
    | inv _ _ u => rw [map_inv]; exact inverse_mem E u
  change algebraOver k (P.omitted h) ≤ E
  rw [P.over_omitted]
  apply Algebra.adjoin_le
  rintro _ (⟨a,rfl⟩ | ⟨a,rfl⟩)
  · exact hc ⟨a,rfl⟩
  exact all a

def omittedBasis : IndexedBasis k (algebraOver k (P.omitted h)) :=
  explicitBasis (rowEndBasis b) _ _ (P.omitted_span h c b l top)

theorem omitted_size : (P.omittedBasis h c b l top).1 ≤ n*n :=
  explicitBasis_length _ _ _ _

end Anchor
end GI.Auxiliary.SingleExponential.Operators
