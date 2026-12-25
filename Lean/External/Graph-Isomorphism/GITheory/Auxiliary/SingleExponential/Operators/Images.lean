module

public import GITheory.Auxiliary.SingleExponential.Operators.Scalars

@[expose] public section

/-!
# Generating the restricted coefficient algebra

All native scalars already occur in the coefficient action. Hence
restricting the ambient field does not require a second set of
scalar generators.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Operators

open GI.FiniteAlgebra GI.Position.Batches Module MulOpposite

variable {K G C V : Type*} [Field K] [Group G] [Ring C] [Algebra K C]
    [AddCommGroup V] [Module K V]
variable {B : Coefficients K G C} (P : Anchor B V)
open GI.Auxiliary.Projection

variable (k : Type*) [Field k] [Algebra k K] [Module k V] [IsScalarTower k K V]

def Semi.over {σ : G →* K ≃+* K} (ρ : Semi σ V) {J : Subgroup G} (j : J ≤ σ.ker) :
    J →* RowEnd k V where
  toFun a := rowOver k (ρ.rows j a)
  map_one' := by rw [map_one]; rfl
  map_mul' a b := by rw [map_mul]; rfl

theorem over_range [Algebra k C] [IsScalarTower k K C] (u : C →ₐ[K] RowEnd K V) :
    algebraOver k u.range = (actionOver k u).range := by
  ext a
  constructor
  · rintro ⟨_,⟨b,rfl⟩,rfl⟩
    exact ⟨b,rfl⟩
  rintro ⟨b,rfl⟩
  exact ⟨_,⟨b,rfl⟩,rfl⟩

namespace Anchor

variable [Algebra k C] [IsScalarTower k K C]
variable {H : Subgroup G} (h : H ≤ B.σ.ker)

theorem over_omitted : algebraOver k (P.omitted h) = Algebra.adjoin k
    (Set.range (actionOver k P.pre) ∪ Set.range (P.ρ.over k h)) := by
  refine le_antisymm ?_ (Algebra.adjoin_le ?_)
  · rintro _ ⟨a,ha,rfl⟩
    let E := Algebra.adjoin k (Set.range (actionOver k P.pre) ∪ Set.range (P.ρ.over k h))
    refine Algebra.adjoin_induction (p := fun b _ => rowOver k b ∈ E) ?_ ?_ ?_ ?_ ha
    · rintro _ (⟨b,rfl⟩ | ⟨t,rfl⟩)
      · exact Algebra.subset_adjoin (Or.inl ⟨b,rfl⟩)
      exact Algebra.subset_adjoin (Or.inr ⟨t,rfl⟩)
    · intro r
      rw [← P.pre.commutes]
      exact Algebra.subset_adjoin (Or.inl ⟨_,rfl⟩)
    · exact fun _ _ _ _ ha hb => E.add_mem ha hb
    exact fun _ _ _ _ ha hb => E.mul_mem ha hb
  rintro _ (⟨b,rfl⟩ | ⟨a,rfl⟩)
  · exact ⟨_,P.pre_mem h b,rfl⟩
  exact ⟨_,P.rows_mem h a,rfl⟩

end Anchor
end GI.Auxiliary.SingleExponential.Operators
