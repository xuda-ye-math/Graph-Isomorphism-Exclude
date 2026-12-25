module

public import GIReduce.LogSquared.Positions.TreeCutInstalled

@[expose] public section

/-!
# Column operations on arbitrary rectangular arrays, including dependent columns
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Cut
open Module GI.FiniteAlgebra GI.FiniteAlgebra.Transport MulOpposite
open scoped GI.LogSquared.Positions.Mixed.Stack
variable {F G V R : Type} [Field F] [Group G] [AddCommGroup V] [Module F V]
    [AddCommGroup R] [Module F R]

theorem columns_le (x y : R →ₗ[F] V) :
    Submodule.span (End F R)ᵐᵒᵖ {x} ≤ Submodule.span (End F R)ᵐᵒᵖ {y} ↔
      x.range ≤ y.range := by
  rw [Submodule.span_singleton_le_iff_mem,Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a,rfl⟩
    exact LinearMap.range_comp_le_range a.unop y
  intro h
  let u := x.codRestrict y.range (fun v => h (LinearMap.mem_range_self x v))
  obtain ⟨a,ha⟩ := Module.projective_lifting_property y.rangeRestrict u y.surjective_rangeRestrict
  exact ⟨op a,LinearMap.ext (fun v => congrArg Subtype.val (LinearMap.congr_fun ha v))⟩

variable [Module.Finite F R]

theorem columns_equal (x y : R →ₗ[F] V) :
    (∃ u : (End F R)ˣ, x.comp u.val = y) ↔ x.range = y.range := by
  change (∃ u : (End F R)ˣ, op u.val • x = y) ↔ _
  rw [← cyclic_eq_iff_unit F,le_antisymm_iff,columns_le,columns_le,← le_antisymm_iff]

theorem column_labels (ρ : ProjectiveRight F G V) (x y : R →ₗ[F] V) :
    mixedSet (Stack.action R ρ) (End F R) x y = labels (coverOf ρ) x.range y.range := by
  ext g
  change (∃ u : (End F R)ˣ, ((ρ.act g).toLinearMap.comp x).comp u.val = y) ↔
    x.range.map (ρ.act g).toLinearMap = y.range
  rw [columns_equal,LinearMap.range_comp]

theorem column_budget [FiniteDimensional F V] (x : R →ₗ[F] V) (e : ℕ) :
    charge e x.range ≤ e * finrank F (R →ₗ[F] V) := by
  rw [charge,Stack.charge]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (LinearMap.finrank_range_le x))

end Cut

end Mixed
end GI.LogSquared.Positions
end

