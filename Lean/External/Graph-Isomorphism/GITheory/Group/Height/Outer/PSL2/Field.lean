module

public import GITheory.Group.Height.Outer.PSL2.Pair
public import Mathlib.Algebra.Ring.Aut

@[expose] public section

/-!
# The field automorphism of an opposite-pair stabilizer

The image of the unit coefficient supplies one nonzero scalar.
The conjugation identity proves multiplicativity of the normalized
additive map on squares, then on all elements by taking differences.
-/

noncomputable section

namespace GI.Height.OuterBudget.RankTwo

variable {F : Type*} [Field F] [Finite F]

theorem first_square_product (e : pair F) (x y : F) :
    first e (x^2 * y) * first e 1 = first e (x^2) * first e y := by
  have hx : first e (x^2) = first e x ^ 2 * second e 1 := by simpa using first_square e x 1
  calc
    _ = first e x ^ 2 * second e y * (first e 1 ^ 2 * second e 1) :=
      congrArg₂ (· * ·) (first_square e x y) (first_second e 1)
    _ = (first e x ^ 2 * second e 1) * (first e 1 ^ 2 * second e y) := by ring
    _ = _ := congrArg₂ (· * ·) hx.symm (first_second e y).symm

theorem first_product (e : pair F) (x y : F) :
    first e (x * y) * first e 1 = first e x * first e y := by
  obtain ⟨a,b,rfl⟩ := LinearRoot.diff_sq x
  rw [sub_mul,map_sub,map_sub,sub_mul,sub_mul,first_square_product,first_square_product]

def normalized (e : pair F) : RingAut F :=
  let f := fun x => first e x / first e 1
  have hi : Function.Injective f := by
    intro x y h
    exact (first e).injective ((div_left_inj₀ (first_one_ne e)).mp h)
  { toEquiv := Equiv.ofBijective f ⟨hi,Finite.surjective_of_injective hi⟩
    map_add' := by
      intro x y
      change first e (x+y) / first e 1 = first e x / first e 1 + first e y / first e 1
      rw [map_add,add_div]
    map_mul' := by
      intro x y
      change first e (x*y) / first e 1 = first e x / first e 1 * (first e y / first e 1)
      have he := first_one_ne e
      field_simp
      exact first_product e x y }

theorem first_normalized (e : pair F) (x : F) :
    first e x = normalized e x * first e 1 :=
  (div_mul_cancel₀ _ (first_one_ne e)).symm

theorem normalized_product (e f : pair F) : normalized (e*f) = normalized e * normalized f := by
  ext x
  apply mul_right_cancel₀ (first_one_ne (e*f))
  rw [← first_normalized,first_mul,first_mul,RingAut.mul_apply]
  rw [first_normalized f x,first_normalized e (normalized f x * first f 1),
    first_normalized e (first f 1),map_mul,mul_assoc]

def fieldMap (F : Type*) [Field F] [Finite F] : pair F →* RingAut F :=
  MonoidHom.mk' normalized normalized_product

theorem field_commute (e f : RingAut F) : e * f = f * e := by
  let u := Units.mapEquiv e.toMulEquiv
  let v := Units.mapEquiv f.toMulEquiv
  have h : u * v = v * u := by
    apply (IsCyclic.mulAutMulEquiv Fˣ).injective
    rw [map_mul,map_mul,mul_comm]
  ext x
  by_cases hx : x = 0
  · simp [hx]
  exact congrArg (fun g : MulAut Fˣ => (g (Units.mk0 x hx) : F)) h

end GI.Height.OuterBudget.RankTwo
