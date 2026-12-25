module

public import GITheory.Group.Wilson.Action.Basic

@[expose] public section

/-!
# The two parameters of the short root group

Four four-dimensional blocks carry the transpose Suzuki action.
The six-dimensional block contains both zero coordinates. The two
parameters are read directly from the first four-dimensional block.
-/

namespace GI.Wilson

open Point

variable {F : Type*} [Field F] {τ : F ≃+* F}

def shortMap (τ : F ≃+* F) (a b : F) (x : Space F) : Space F
  | bm4 => x bm4 + a*x am4 + b*x am3 + (a^2*τ a + a*b + τ b)*x bm3
  | am4 => x am4 + τ a*x am3 + (a*τ a + b)*x bm3
  | am3 => x am3 + a*x bm3
  | am2 => x am2 + a*x bm2 + b*x bp1 + (a^2*τ a + a*b + τ b)*x am1
  | bm2 => x bm2 + τ a*x bp1 + (a*τ a + b)*x am1
  | bp1 => x bp1 + a*x am1
  | ap1 => x ap1 + a*x bm1 + b*x bp2 + (a^2*τ a + a*b + τ b)*x ap2
  | bm1 => x bm1 + τ a*x bp2 + (a*τ a + b)*x ap2
  | bp2 => x bp2 + a*x ap2
  | bp3 => x bp3 + a*x ap3 + b*x ap4 + (a^2*τ a + a*b + τ b)*x bp4
  | ap3 => x ap3 + τ a*x ap4 + (a*τ a + b)*x bp4
  | ap4 => x ap4 + a*x bp4
  | m2 => x m2 + τ a*x m1 + (a*τ a + b)*x az + τ b*x p1 +
      (b^2 + τ a*(τ b + a^2*τ a))*x p2
  | m1 => x m1 + a*x az + a^2*x p1 + (τ b + a^2*τ a)*x p2
  | z => x z + a*x p1 + b*x p2
  | p1 => x p1 + τ a*x p2
  | i => x i

theorem shortMap_zero (τ : F ≃+* F) (x : Space F) : shortMap τ 0 0 x = x := by
  funext i
  cases i <;> simp [shortMap]

variable [CharP F 2]

theorem shortMap_one (τ : F ≃+* F) (x : Space F) : shortMap τ 1 1 x = step x := by
  funext i
  cases i <;> simp [shortMap,step,CharTwo.add_self_eq_zero]

theorem shortMap_mul (hτ : Twist τ) (a b c d : F) (x : Space F) :
    shortMap τ a b (shortMap τ c d x) = shortMap τ (a+c) (b+d+a*τ c) x := by
  funext i
  cases i <;>
    simp only [shortMap,map_mul,map_add,hτ c,CharTwo.add_sq] <;>
    ring_nf <;> simp [CharTwo.two_eq_zero,show (3 : F) = 1 by
      rw [show (3:F) = 2+1 by ring,CharTwo.two_eq_zero,zero_add]]

def swift (hτ : Twist τ) (a b : F) : Ambient F where
  toFun := shortMap τ a b
  invFun := shortMap τ a (b+a*τ a)
  left_inv x := by rw [shortMap_mul hτ]; simpa [CharTwo.add_self_eq_zero,add_comm,
    add_left_comm,add_assoc] using shortMap_zero τ x
  right_inv x := by rw [shortMap_mul hτ]; simpa [CharTwo.add_self_eq_zero,add_comm,
    add_left_comm,add_assoc] using shortMap_zero τ x
  map_add' x y := by
    funext i
    cases i <;> simp only [shortMap,Pi.add_apply] <;> ring
  map_smul' c x := by
    funext i
    cases i <;> simp only [shortMap,Pi.smul_apply,RingHom.id_apply,smul_eq_mul] <;> ring

theorem swift_apply (hτ : Twist τ) (a b : F) (x : Space F) :
    swift hτ a b x = shortMap τ a b x := rfl

theorem swift_zero (hτ : Twist τ) : swift hτ 0 0 = 1 :=
  LinearEquiv.ext (shortMap_zero τ)

theorem swift_one (hτ : Twist τ) : swift hτ 1 1 = short F :=
  LinearEquiv.ext (shortMap_one τ)

theorem swift_mul (hτ : Twist τ) (a b c d : F) :
    swift hτ a b * swift hτ c d = swift hτ (a+c) (b+d+a*τ c) :=
  LinearEquiv.ext (shortMap_mul hτ a b c d)

theorem swift_inv (hτ : Twist τ) (a b : F) :
    (swift hτ a b)⁻¹ = swift hτ a (b+a*τ a) := LinearEquiv.ext fun _ => rfl

theorem swift_injective (hτ : Twist τ) {a b c d : F} (h : swift hτ a b = swift hτ c d) :
    a = c ∧ b = d := by
  have he (j : Point) := congrArg (fun f : Ambient F => f (Pi.single j 1) bm4) h
  constructor
  · simpa [swift_apply,shortMap,Pi.single_apply] using he am4
  simpa [swift_apply,shortMap,Pi.single_apply] using he am3

end GI.Wilson
