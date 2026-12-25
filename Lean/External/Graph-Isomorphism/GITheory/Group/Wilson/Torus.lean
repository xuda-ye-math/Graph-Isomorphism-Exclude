module

public import GITheory.Group.Wilson.Long

@[expose] public section

/-!
# The two-parameter diagonal subgroup

For the eigenvalues see
[Wilson, §4](https://webspace.maths.qmul.ac.uk/r.a.wilson/pubs_files/ReeF4alg.pdf#page=6).
The specialization at inverse parameters normalizes the long-root
group and induces every square scalar.
-/

namespace GI.Wilson

open Point
variable {F : Type*} [Field F] (τ : F ≃+* F)

def image (a : Fˣ) : Fˣ := Units.map τ.toRingHom.toMonoidHom a

def weight (a b : Fˣ) : Point → Fˣ
  | m4 => a
  | p4 => a⁻¹
  | bm4 => b
  | bp4 => b⁻¹
  | am4 => image τ a / a * (image τ b / b)
  | ap4 => (image τ a / a * (image τ b / b))⁻¹
  | m3 => image τ a / a
  | p3 => (image τ a / a)⁻¹
  | bm3 => image τ a / b
  | bp3 => (image τ a / b)⁻¹
  | am3 => a*b / image τ b
  | ap3 => (a*b / image τ b)⁻¹
  | m2 => image τ b / a
  | p2 => (image τ b / a)⁻¹
  | bm2 => image τ b / b
  | bp2 => (image τ b / b)⁻¹
  | am2 => a*b / image τ a
  | ap2 => (a*b / image τ a)⁻¹
  | m1 => a*b^2 / (image τ a * image τ b)
  | p1 => (a*b^2 / (image τ a * image τ b))⁻¹
  | bp1 => a^2*b / (image τ a * image τ b)
  | bm1 => (a^2*b / (image τ a * image τ b))⁻¹
  | am1 => a / b
  | ap1 => (a / b)⁻¹
  | z | az => 1

def torus (a b : Fˣ) : Ambient F where
  toFun x i := (weight τ a b i : F) * x i
  invFun x i := ((weight τ a b i)⁻¹ : Fˣ).val * x i
  left_inv x := funext fun _ => by dsimp; rw [← mul_assoc,Units.inv_mul,one_mul]
  right_inv x := funext fun _ => by dsimp; rw [← mul_assoc,Units.mul_inv,one_mul]
  map_add' x y := funext fun _ => mul_add _ _ _
  map_smul' c x := funext fun _ => mul_left_comm _ c _

theorem torus_apply (a b : Fˣ) (x : Space F) (i : Point) :
    torus τ a b x i = (weight τ a b i : F) * x i := rfl

theorem image_apply (a : Fˣ) : (image τ a : F) = τ (a:F) := rfl

variable [CharP F 2]

theorem scale (c : Fˣ) (u : F) :
    torus τ c c⁻¹ * long τ u = long τ ((c:F)^2 * u) * torus τ c c⁻¹ := by
  apply LinearEquiv.ext
  intro x
  funext i
  cases i <;> simp only [mul_apply_eq_comp,long_apply,torus_apply,shear] <;>
    simp [weight,image_apply] <;> field_simp

def root : Chevalley.Root F (Ambient F) where
  x := long τ
  h c := torus τ c c⁻¹
  add := long_add τ
  scale := scale τ
  ne := long_ne τ

end GI.Wilson
