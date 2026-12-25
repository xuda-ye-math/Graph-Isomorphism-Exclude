module

public import GITheory.Algebra.Finite.Solvable.Layer

@[expose] public section

/-!
# Commutator characters on the cover

When the derived subgroup lies in a subgroup centralizing the layer
in the image, taking the commutator with a fixed layer element gives
a homomorphism into the scalar image. This needs no bound on the size
of the derived subgroup or of the kernel of the linear action.
-/

namespace GI.FiniteAlgebra.Solvable

open Subgroup
open scoped commutatorElement

variable {G H : Type*} [Group G] [Group H] (f : G →* H) {A D : Subgroup G}
    (hd : ⁅D,D⁆ ≤ A) (hc : A ≤ commuteWith f D)

def character (x : D) : D →* A.map f where
  toFun y := ⟨f ⁅x.val,y.val⁆,Subgroup.mem_map_of_mem f
    (hd (commutator_mem_commutator x.property y.property))⟩
  map_one' := Subtype.ext (by change f ⁅x.val,(1 : G)⁆ = 1; simp)
  map_mul' y z := by
    apply Subtype.ext
    change f ⁅x.val,y.val*z.val⁆ = f ⁅x.val,y.val⁆ * f ⁅x.val,z.val⁆
    have he : ⁅x.val,y.val*z.val⁆ = ⁅x.val,y.val⁆ * (y.val * ⁅x.val,z.val⁆ * y.val⁻¹) := by
      simp only [commutatorElement_def]
      group
    have hm : ⁅x.val,z.val⁆ ∈ A := hd (commutator_mem_commutator x.property z.property)
    have hk := (commuteWith_iff _ _ _).mp (hc hm) y.val y.property
    rw [he,map_mul,map_mul,map_mul,map_inv,hk,mul_inv_cancel_right]

variable {R : Type*} [Monoid R] (φ : A.map f →* R) (hi : Function.Injective φ)

def unitCharacter (x : D) : D →* Rˣ :=
  (φ.comp (character f hd hc x)).toHomUnits

include hi in
theorem unitCharacter_iff (x y : D) :
    unitCharacter f hd hc φ x y = 1 ↔ f x.val * f y.val = f y.val * f x.val := by
  rw [← Units.val_inj]
  change φ (character f hd hc x y) = 1 ↔ _
  rw [← map_one φ,hi.eq_iff,Subtype.ext_iff]
  change f ⁅x.val,y.val⁆ = 1 ↔ _
  rw [map_commutatorElement,commutatorElement_eq_one_iff_mul_comm]

end GI.FiniteAlgebra.Solvable
