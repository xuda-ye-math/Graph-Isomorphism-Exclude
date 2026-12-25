module

public import GITheory.Group.Classical.Derived

@[expose] public section

/-!
# Classical forms with hyperbolic summands

The parallel statements for quadratic and Hermitian forms use
respectively the ordinary and the twisted contragredient actions.
No hypothesis is needed on the form on the last summand.
-/

namespace GI.ClassicalGroup

open Matrix
variable {F V ι Z : Type*} [Field F] [Fintype ι] [DecidableEq ι]
  [AddCommGroup V] [Module F V] [AddCommGroup Z] [Module F Z]

def isometries (B : V → V → F) : Subgroup (V ≃ₗ[F] V) where
  carrier := {g | ∀ x y, B (g x) (g y) = B x y}
  one_mem' := fun _ _ => rfl
  mul_mem' := by
    intro g h hg hh x y
    exact (hg _ _).trans (hh _ _)
  inv_mem' := by
    intro g hg x y
    change B (g.symm x) (g.symm y) = B x y
    simpa only [LinearEquiv.apply_symm_apply] using (hg (g.symm x) (g.symm y)).symm

def quadratic (q : Z → F) (x : Space ι F Z) : F :=
  x.1 ⬝ᵥ x.2.1 + q x.2.2

def orthogonal (ι : Type*) [Fintype ι] (q : Z → F) :
    Subgroup (Space ι F Z ≃ₗ[F] Space ι F Z) :=
  isometries fun x _ => quadratic q x

omit [DecidableEq ι] in
theorem mem_orthogonal (q : Z → F) (g : Space ι F Z ≃ₗ[F] Space ι F Z) :
    g ∈ orthogonal ι q ↔ ∀ x, quadratic q (g x) = quadratic q x :=
  ⟨fun h x => h x x,fun h x _ => h x⟩

variable (σ : F ≃+* F)

def pairing (x y : ι → F) : F := (σ ∘ x) ⬝ᵥ y

def hermitian (B : Z → Z → F) (x y : Space ι F Z) : F :=
  pairing σ x.1 y.2.1 + σ (pairing σ y.1 x.2.1) + B x.2.2 y.2.2

def unitary (ι : Type*) [Fintype ι] (B : Z → Z → F) :
    Subgroup (Space ι F Z ≃ₗ[F] Space ι F Z) :=
  isometries (hermitian σ B)

theorem twisted (g : SpecialLinearGroup ι F) :
    (g.val.map σ)ᵀ * contra σ g = 1 := by
  change _ * (g⁻¹.val)ᵀ.map σ = _
  rw [transpose_map,← transpose_mul,← Matrix.map_mul,← SpecialLinearGroup.coe_mul,
    inv_mul_cancel,SpecialLinearGroup.coe_one,Matrix.map_one σ (map_zero σ) (map_one σ),
    transpose_one]

theorem pairing_block (g : SpecialLinearGroup ι F) (x y : ι → F) :
    pairing σ (g.val *ᵥ x) (contra σ g *ᵥ y) = pairing σ x y := by
  have he : σ ∘ (g.val *ᵥ x) = g.val.map σ *ᵥ (σ ∘ x) :=
    funext (σ.toRingHom.map_mulVec g.val x)
  rw [pairing,he,dotProduct_mulVec,vecMul_mulVec,twisted,vecMul_one,pairing]

variable {k : ℕ}

theorem contains_orthogonal (q : Z → F) :
    Contains (RingEquiv.refl F) (orthogonal (Pair k) q) := by
  intro g
  apply (mem_orthogonal _ _).mpr
  intro x
  rw [block_apply,quadratic,quadratic]
  exact congrArg (· + q x.2.2) (pairing_block (RingEquiv.refl F) g x.1 x.2.1)

theorem contains_unitary (B : Z → Z → F) :
    Contains σ (unitary σ (Pair k) B) := by
  intro g x y
  simp only [hermitian,block_apply,pairing_block]

end GI.ClassicalGroup
