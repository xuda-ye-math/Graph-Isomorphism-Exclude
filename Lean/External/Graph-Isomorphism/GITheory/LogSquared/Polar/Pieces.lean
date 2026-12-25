module

public import GITheory.LogSquared.Polar.Chart

@[expose] public section

/-!
# Restricting both radicals to the active block
-/

set_option autoImplicit false
namespace GI.LogSquared.Polar
open Matrix GI.LogSquared.Dense
open scoped MatrixGroups
variable {F : Type} [Field F] {k l m : ℕ} (σ : F ≃+* F) (δ : F)
variable {G : Type} [Group G]
variable {Z : Type} [AddCommGroup Z] [Module F Z]

namespace Chart
variable (C : Chart F G Z l) (D : Block F l k)

def other := opposite C.twist D

def plus (x : Triangle F k) := C.up.act (insertAt C.twist D.put (strict x))
def minus (x : Triangle F k) := C.down.act (insertAt C.twist (C.other D).put (strict x))
def base (g : SL(k,F)) := C.levi (extend D g)

theorem plus_apply (a : Triangle F k) (x y : Vec F l) (z : Z) :
    C.rep (C.plus D a) (x,y,z) =
      (x + D.put *ᵥ (fold C.twist C.sign (strict a) *ᵥ ((C.other D).get *ᵥ y)),y,z) := by
  rw [plus,C.upper,insertAt_val,fold_congr _ _ C.twice,← mulVec_mulVec,← mulVec_mulVec]
  rfl

theorem minus_apply (a : Triangle F k) (x y : Vec F l) (z : Z) :
    C.rep (C.minus D a) (x,y,z) =
      (x,y + (C.other D).put *ᵥ (fold C.twist C.sign (strict a) *ᵥ (D.get *ᵥ x)),z) := by
  have he : adj C.twist (C.other D).put = D.get := adj_twice _ C.twice _
  rw [minus,C.lower,insertAt_val,fold_congr _ _ C.twice,he,← mulVec_mulVec,← mulVec_mulVec]

theorem base_apply (g : SL(k,F)) (x y : Vec F l) (z : Z) :
    C.rep (C.base D g) (x,y,z) = ((extend D g).val *ᵥ x,
      (extend (C.other D) (mate C.twist g)).val *ᵥ y,z) := by
  rw [base,C.diagonal,extend_mate]
  rfl

variable [Finite G] [Finite F] {H : Subgroup G}
    (h : ∀ g, C.base D g ∈ H) (hk : 4 ≤ k) (ht : H.index < Nat.card F^(k.choose 2))

include h hk ht in
theorem plus_mem (a : Triangle F k) : C.plus D a ∈ H :=
  amplified C.up_covariant D h hk ht a

include h hk ht in
theorem minus_mem (a : Triangle F k) : C.minus D a ∈ H := by
  apply amplified C.down_covariant (C.other D) _ hk ht a
  intro g
  have he := extend_mate C.twist D (mate C.twist g)
  rw [mate_twice _ C.twice] at he
  change C.levi (mate C.twist (extend (opposite C.twist D) g)) ∈ H
  rw [← he,mate_twice _ C.twice]
  exact h _

end Chart
end GI.LogSquared.Polar
