module

public import GIReduce.Auxiliary.Input

@[expose] public section

/-!
# Scalar coefficients in a span comparison

Over the ground field, multiplying a subspace by a unit fixes it.
The auxiliary problem therefore tests the underlying projective
subspace action. This includes the zero subspace.
-/

noncomputable section
namespace GI.Auxiliary.Scalar

open GI.Position.Batches MulOpposite

variable {F G V : Type} [Field F] [Group G] [AddCommGroup V] [Module F V]

scoped instance module : Module Fᵐᵒᵖ V :=
  Module.compHom V (RingEquiv.toOpposite F).symm.toRingHom

scoped instance tower : IsScalarTower F Fᵐᵒᵖ V where
  smul_assoc c d x := smul_assoc c d.unop x

theorem apply_op (r : F) (x : V) : op r • x = r • x := rfl

theorem aligns (D : Context F G V F) (U W : Submodule F V) (g : G) :
    D.aligns U W g ↔ D.action.subspaces.act U g = W := by
  constructor
  · rintro ⟨u,rfl⟩
    change U.map (D.action.act g).toLinearMap = _
    apply le_antisymm
    · rintro _ ⟨x,hx,rfl⟩
      refine ⟨(↑u⁻¹ : F) • x,U.smul_mem _ hx,?_⟩
      change (u : F) • D.action.act g ((↑u⁻¹ : F) • x) = D.action.act g x
      rw [map_smul,← mul_smul,Units.mul_inv,one_smul]
    · rintro _ ⟨x,hx,rfl⟩
      refine ⟨(u : F) • x,U.smul_mem _ hx,?_⟩
      exact map_smul (D.action.act g) (u : F) x
  · intro h
    exact ⟨1,by rw [D.move_basic]; exact h⟩

end GI.Auxiliary.Scalar
