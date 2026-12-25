module

public import GITheory.Group.Height.Outer.PSL2.Diagonal
public import GITheory.Group.Height.Outer.Local

@[expose] public section

/-!
# The outer group of PSL₂ over any finite field is abelian

The field parts commute. Their effect on the unit coefficients is
trivial modulo squares. The missing square is precisely the scaling
already induced by a determinant-one diagonal element.
-/

namespace GI.Height.OuterBudget.RankTwo

open GI.Simple
open scoped MatrixGroups

variable {F : Type*} [Field F] [Finite F]

theorem field_square (σ : RingAut F) {x : F} (hx : x ≠ 0) : IsSquare (σ x / x) := by
  by_cases h : ringChar F = 2
  · exact FiniteField.isSquare_of_char_two h _
  let := Fintype.ofFinite F
  rw [FiniteField.isSquare_iff h (div_ne_zero ((map_ne_zero σ).mpr hx) hx),div_pow,← map_pow]
  rcases FiniteField.pow_dichotomy h hx with hs|hs <;> simp [hs]

theorem product_square (e f : pair F) : IsSquare (first (e*f) 1 / first (f*e) 1) := by
  have he := field_square (normalized e) (first_one_ne f)
  have hf := field_square (normalized f) (first_one_ne e)
  rw [first_mul,first_mul,first_normalized e (first f 1),first_normalized f (first e 1)]
  convert he.div hf using 1
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

theorem project_commute (e f : pair F) : project F e * project F f = project F f * project F e := by
  rw [← map_mul,← map_mul]
  apply same_class_of_normalized _ (product_square e f)
  rw [normalized_product,normalized_product,field_commute]

theorem outer_abelian (F : Type*) [Field F] [Finite F] : IsMulCommutative (Outer PSL(2,F)) := by
  apply isMulCommutative_iff.mpr
  intro x y
  obtain ⟨e,rfl⟩ := project_onto F x
  obtain ⟨f,rfl⟩ := project_onto F y
  exact project_commute e f

theorem derived {T : Type*} [Group T] (e : PSL(2,F) ≃* T) :
    Subgroup.derivedSeries (Outer T) 1 = ⊥ := by
  have h : Subgroup.derivedSeries (Outer PSL(2,F)) 1 = ⊥ :=
    (commutator_eq_bot_iff _).mpr (outer_abelian F)
  rw [← Subgroup.map_derivedSeries_eq (f := (outerCongr e).toMonoidHom) (outerCongr e).surjective,
    h,Subgroup.map_bot]

theorem low {T : Type} [Group T] [Finite T] (e : PSL(2,F) ≃* T) : Low T :=
  ⟨1,(show 1^2 ≤ 256*2^64 by decide).trans
    (Nat.mul_le_mul_left _ (le_max_left _ _)),Fits.of_derived (derived e)⟩

end GI.Height.OuterBudget.RankTwo
