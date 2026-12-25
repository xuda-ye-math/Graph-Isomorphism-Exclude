module

public import GITheory.Group.Wilson.Order
public import GITheory.Group.Suzuki.Twist

@[expose] public section

/-!
# Twists and positive roots in the large Ree model

Number the roots in cyclic order from zero through fifteen. The
positive interval is zero through seven. The two simple roots are
the short root zero and the long root seven. The first reflection
sends `j` to `8-j`, the second sends `j` to `6-j` and the product
acts by a turn of two positions.
-/

namespace GI.Wilson

variable {F : Type*} [Field F]

def Twist (τ : F ≃+* F) : Prop := ∀ x : F, τ (τ x) = x^2

variable [CharP F 2]

theorem iterate_twist [Finite F] {m : ℕ} (hc : Nat.card F = 2^(2*m+1)) :
    Twist (iterateFrobeniusEquiv F 2 (m+1)) := Suzuki.twist hc

def turn (F : Type*) [Field F] [CharP F 2] : Ambient F := rho F * sigma F

theorem turn_eight (F : Type*) [Field F] [CharP F 2] : (turn F)^8 = 1 := dihedral.1

def spin (F : Type*) [Field F] [CharP F 2] (j : ℕ) (g : Ambient F) : Ambient F :=
  turn F ^ j * g * (turn F ^ j)⁻¹

theorem spin_zero (g : Ambient F) : spin F 0 g = g := by simp [spin]

theorem spin_eight (j : ℕ) (g : Ambient F) : spin F (j+8) g = spin F j g := by
  rw [spin,spin,pow_add,turn_eight,mul_one]

end GI.Wilson
