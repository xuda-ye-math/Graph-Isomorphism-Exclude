module

public import GITheory.Group.Height.Outer.Orthogonal.Levi.Block

@[expose] public section

/-!
# The stabilizer of the first isotropic axis

This subgroup is taken inside the derived orthogonal group. Its
normalizer in the full orthogonal group contains all complementary
isometries, whether or not they themselves belong to the derived group.
-/

namespace GI.Height.OuterBudget.Quad

open GI.Orthogonal

variable {F Z : Type*} [Field F] [AddCommGroup Z] [Module F Z]

def axis (R : QuadraticForm F Z) : Subgroup (Omega R) where
  carrier := {g | ∃ c : F, c ≠ 0 ∧ g.val (left F Z) = c • left F Z}
  one_mem' := ⟨1, one_ne_zero, (one_smul F _).symm⟩
  mul_mem' := by
    rintro g h ⟨a,ha,he⟩ ⟨b,hb,hf⟩
    exact ⟨b * a, mul_ne_zero hb ha, by rw [mul_apply, hf, map_smul, he, smul_smul]⟩
  inv_mem' := by
    rintro g ⟨a,ha,he⟩
    refine ⟨a⁻¹, inv_ne_zero ha, g.val.injective ?_⟩
    change g.val (g.val.symm (left F Z)) = _
    rw [g.val.apply_symm_apply, map_smul, he, inv_smul_smul₀ ha]

variable {R : QuadraticForm F Z}

theorem mem_axis (g : Omega R) :
    g ∈ axis R ↔ ∃ c : F, c ≠ 0 ∧ g.val (left F Z) = c • left F Z := Iff.rfl

end GI.Height.OuterBudget.Quad
