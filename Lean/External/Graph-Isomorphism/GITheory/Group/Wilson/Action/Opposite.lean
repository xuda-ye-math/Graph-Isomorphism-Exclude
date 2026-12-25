module

public import GITheory.Group.Wilson.Action.Roots

@[expose] public section

/-!
# Action of the longest Weyl element on the root subgroups

After four turns each nonzero weight is exchanged with its negative.
The action agrees with the corresponding simple reflection on each
of the two simple root groups.
-/

namespace GI.Wilson

open Point

def oppositePoint : Point → Point
  | m4 => p4 | m3 => p3 | m2 => p2 | m1 => p1
  | p4 => m4 | p3 => m3 | p2 => m2 | p1 => m1
  | am4 => ap4 | am3 => ap3 | am2 => ap2 | am1 => ap1
  | ap4 => am4 | ap3 => am3 | ap2 => am2 | ap1 => am1
  | bm4 => bp4 | bm3 => bp3 | bm2 => bp2 | bm1 => bp1
  | bp4 => bm4 | bp3 => bm3 | bp2 => bm2 | bp1 => bm1
  | i => i

variable {F : Type*} [Field F] [CharP F 2] {τ : F ≃+* F}

theorem turn_four (x : Space F) (i : Point) : (turn F ^ 4) x i = x (oppositePoint i) := by
  have hh (y : Space F) : turn F y = fun j => swap y (first j) := rfl
  rw [show 4 = 2+2 by decide,pow_add,pow_two]
  cases i <;> simp only [mul_apply_eq_comp,hh,oppositePoint,swap,first,second,
    add_assoc,CharTwo.add_self_eq_zero,add_zero]

theorem turn_four_inv (F : Type*) [Field F] [CharP F 2] :
    (turn F ^ 4)⁻¹ = turn F ^ 4 := by
  apply inv_eq_of_mul_eq_one_right
  rw [← pow_add]
  exact turn_eight F

theorem rho_swift (hτ : Twist τ) (a b : F) :
    rho F * swift hτ a b * (rho F)⁻¹ = spin F 4 (swift hτ a b) := by
  rw [spin,turn_four_inv]
  apply LinearEquiv.ext
  intro x
  funext i
  change shortMap τ a b (fun j => x (first j)) (first i) =
    ((turn F^4) (shortMap τ a b ((turn F^4) x))) i
  rw [turn_four]
  cases i <;> simp only [first,oppositePoint,shortMap,turn_four]

theorem sigma_long (τ : F ≃+* F) (u : F) :
    sigma F * long τ u * (sigma F)⁻¹ = spin F 4 (long τ u) := by
  rw [spin,turn_four_inv]
  apply LinearEquiv.ext
  intro x
  funext i
  change swap (shear τ u (swap x)) i = ((turn F^4) (shear τ u ((turn F^4) x))) i
  rw [turn_four]
  cases i <;> simp only [swap,second,oppositePoint,shear,turn_four] <;>
    ring_nf
  simp [CharTwo.two_eq_zero]

end GI.Wilson
