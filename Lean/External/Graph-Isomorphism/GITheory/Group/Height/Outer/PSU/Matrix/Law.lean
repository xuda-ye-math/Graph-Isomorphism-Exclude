module

public import GITheory.Group.Height.Outer.PSU.Matrix.Shift

@[expose] public section

/-!
# The unitary translation law

Evaluation at the first basis vector recovers both parameters.
The product adds the middle coordinates and contributes a Hermitian
correction to the last coordinate. Inversion conjugates the latter.
-/

namespace GI.Height.OuterBudget.Unitary

variable {F ι : Type*} [Field F] [StarRing F] [Fintype ι]

theorem admissible_zero : Admissible (0 : ι → F) 0 := by simp [Admissible]

theorem Admissible.mul {x y : ι → F} {z t : F} (hx : Admissible x z) (hy : Admissible y t) :
    Admissible (x+y) (z+t-B x y) := by
  rw [Admissible,star_sub,star_add,star_B,add_B,B_add,B_add,hx.diagonal,hy.diagonal]
  ring

theorem Admissible.inv {x : ι → F} {z : F} (hx : Admissible x z) :
    Admissible (-x) (star z) := by
  rw [Admissible,star_star,add_comm,hx]
  simp [B]

theorem shift_mul (x : ι → F) (z : F) (hx : Admissible x z)
    (y : ι → F) (t : F) (hy : Admissible y t) :
    shift x z hx * shift y t hy = shift (x+y) (z+t-B x y) (hx.mul hy) := by
  apply Subtype.ext
  apply LinearEquiv.ext
  intro v
  rw [mul_apply,shift_apply,shift_apply,shift_apply]
  simp only [Prod.ext_iff,add_B,B_add,B_smul,true_and]
  constructor
  · rw [smul_add,add_assoc,add_comm (v.1 • y)]
  ring

theorem shift_at_one (x : ι → F) (z : F) (hx : Admissible x z) :
    (shift x z hx).val (1,0,0) = (1,x,z) := by
  rw [shift_apply]
  simp

theorem shift_eq_iff {x y : ι → F} {z t : F} {hx : Admissible x z} {hy : Admissible y t} :
    shift x z hx = shift y t hy ↔ x = y ∧ z = t := by
  constructor
  · intro h
    have he := congrArg (fun g : SU ι F => g.val (1,0,0)) h
    simpa only [shift_at_one,Prod.mk.injEq,true_and] using he
  rintro ⟨rfl,rfl⟩
  rfl

theorem shift_zero : shift (0 : ι → F) 0 admissible_zero = 1 := by
  apply Subtype.ext
  apply LinearEquiv.ext
  intro v
  rw [shift_apply]
  change _ = v
  simp

theorem shift_eq_one_iff {x : ι → F} {z : F} {hx : Admissible x z} :
    shift x z hx = 1 ↔ x = 0 ∧ z = 0 := by
  rw [← shift_zero,shift_eq_iff]

theorem shift_inv (x : ι → F) (z : F) (hx : Admissible x z) :
    (shift x z hx)⁻¹ = shift (-x) (star z) hx.inv := by
  apply inv_eq_of_mul_eq_one_right
  rw [shift_mul,shift_eq_one_iff,add_neg_cancel,hx]
  simp [B]

end GI.Height.OuterBudget.Unitary
