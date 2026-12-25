module

public import GITheory.LogSquared.Polar.Adjoint

@[expose] public section

/-!
# Split alternating form

The extra coordinate is ignored here. For the faithful pairing used in
the count the extra summand will have dimension zero.
-/

set_option autoImplicit false
namespace GI.LogSquared.Polar
open Matrix GI.LogSquared.Dense
open scoped MatrixGroups
variable {F : Type} [Field F] {k l m : ℕ} (σ : F ≃+* F) (δ : F)
variable {G : Type} [Group G]
variable {Z : Type} [AddCommGroup Z] [Module F Z]

open GI.ClassicalGroup

def alternating (x y : Whole F Z l) : F :=
  x.1 ⬝ᵥ y.2.1 - x.2.1 ⬝ᵥ y.1

theorem balanced (X : Square F l) (x y : Vec F l) :
    (fold (RingEquiv.refl F) 1 X *ᵥ x) ⬝ᵥ y =
      x ⬝ᵥ (fold (RingEquiv.refl F) 1 X *ᵥ y) := by
  let σ := RingEquiv.refl F
  have hh : adj σ (fold σ 1 X) = fold σ 1 X := by
    change adj σ (X + (1 : F) • adj σ X) = X + (1 : F) • adj σ X
    rw [one_smul,adj_add,adj_twice σ (fun _ => rfl),add_comm]
  have he := adj_pair σ (fold σ 1 X) x y
  rw [hh] at he
  exact he

theorem symplectic_inside :
    (standard (RingEquiv.refl F) 1 Z l (fun _ => rfl)).Inside (isometries alternating) := by
  refine ⟨?_,?_,?_⟩
  · intro g x y
    let σ := RingEquiv.refl F
    change alternating (block σ Z g x) (block σ Z g y) = alternating x y
    rw [alternating,block_apply,block_apply,alternating]
    refine congrArg₂ (· - ·) (pairing_block σ g x.1 y.2.1) ?_
    rw [dotProduct_comm,dotProduct_comm x.2.1 y.1]
    exact pairing_block σ g y.1 x.2.1
  · intro X x y
    let U := upperMove Z (fold (RingEquiv.refl F) 1 X)
    change alternating (U x) (U y) = alternating x y
    simp only [alternating,U,upperMove,LinearEquiv.coe_mk,LinearMap.coe_mk,
      AddHom.coe_mk,add_dotProduct,dotProduct_add,balanced]
    abel
  intro X x y
  let U := lowerMove Z (fold (RingEquiv.refl F) 1 X)
  change alternating (U x) (U y) = alternating x y
  simp only [alternating,U,lowerMove,LinearEquiv.coe_mk,LinearMap.coe_mk,
    AddHom.coe_mk,add_dotProduct,dotProduct_add,balanced]
  abel

end GI.LogSquared.Polar
