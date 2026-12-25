module

public import GITheory.Group.Height.Outer.PSU.Matrix.Kernel

@[expose] public section

/-!
# Split torus action on translations

A fixed scalar acts on the middle parameter by scalar multiplication
and on the last parameter through its square.
-/

namespace GI.Height.OuterBudget.Unitary

variable {F ι : Type*} [Field F] [StarRing F] [Fintype ι]

theorem Admissible.scale {x : ι → F} {z t : F} (hx : Admissible x z) (hf : star t = t) :
    Admissible (t • x) (t^2*z) := by
  rw [Admissible,star_mul,star_pow,smul_B,B_smul,hf,hx.diagonal]
  ring

theorem torus_shift (t : F) (hn : t ≠ 0) (hf : star t = t)
    (x : ι → F) (z : F) (hx : Admissible x z) :
    torus ι t hn hf * shift x z hx * (torus ι t hn hf)⁻¹ =
      shift (t • x) (t^2*z) (hx.scale hf) := by
  rw [mul_inv_eq_iff_eq_mul]
  apply Subtype.ext
  apply LinearEquiv.ext
  intro v
  rw [mul_apply,mul_apply,torus_apply,shift_apply,shift_apply,torus_apply]
  simp only [Prod.ext_iff,smul_B,hf,smul_smul,true_and]
  constructor
  · rw [mul_comm _ t,← mul_assoc,mul_inv_cancel₀ hn,one_mul]
  field_simp

end GI.Height.OuterBudget.Unitary
