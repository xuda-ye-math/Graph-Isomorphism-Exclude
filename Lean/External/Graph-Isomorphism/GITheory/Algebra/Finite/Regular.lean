module

public import GITheory.Algebra.Finite.Cancellation

@[expose] public section

/-!
# Unit-regularity modulo the Jacobson radical

A partial inverse of a prescribed element extends to an invertible inner
inverse in a finite-dimensional semisimple algebra. Apply that result in
the semisimple quotient to obtain a unit of the form a+(1-ab)z in the
original algebra. There is no restriction on the base field.
-/

namespace GI.FiniteAlgebra

open Module

variable {B : Type*} [Ring B] {x y a : B}

namespace Cut

theorem reverse_inverse (F : Type*) [Field F] [Algebra F B] [Module.Finite F B]
    (h : y*x = 1) : x*y = 1 := by
  have hi : Function.Injective (LinearMap.mulLeft F x) := by
    intro b c he
    change x*b = x*c at he
    have hb := congrArg (y * ·) he
    rwa [← mul_assoc, ← mul_assoc, h, one_mul, one_mul] at hb
  obtain ⟨b,hb⟩ := LinearMap.injective_iff_surjective.mp hi 1
  change x*b = 1 at hb
  rw [show y = b by calc
    y = y*(x*b) := by rw [hb,mul_one]
    _ = b := by rw [← mul_assoc, h, one_mul], hb]

theorem terminal_inverse (F : Type*) [Field F] [Algebra F B] [Module.Finite F B]
    (s : Pair 1 1 x y) (h : Terminal 1 1 x y) : y*x = 1 := by
  let i := rem 1 x y
  let W := LinearMap.ker (LinearMap.mulRight F i - LinearMap.id)
  have hw (z : B) : z ∈ W ↔ z*i = z := by
    rw [show W = _ from rfl, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
    rfl
  let T : W →ₗ[F] W := (LinearMap.mulLeft F y).restrict fun z hz =>
    (hw _).mpr (by change y*z*i = y*z; rw [mul_assoc,(hw z).mp hz])
  have ht (z : W) : x * (T z).val = z.val := by
    have hz : (1-x*y)*z.val*i = 0 := h z.val
    rw [mul_assoc, (hw z.val).mp z.property, sub_mul, one_mul, sub_eq_zero] at hz
    change x*(y*z.val) = _
    rw [← mul_assoc]; exact hz.symm
  have hi : Function.Injective T := fun z w he =>
    Subtype.ext ((ht z).symm.trans ((congrArg (fun v : W => x*v.val) he).trans (ht w)))
  obtain ⟨z,hz⟩ := LinearMap.injective_iff_surjective.mp hi ⟨i,(hw i).mpr s.rem_idem⟩
  have he : y*z.val = i := congrArg Subtype.val hz
  have h₀ : i = 0 := by
    calc
      i = i*i := s.rem_idem.eq.symm
      _ = i*(y*z.val) := by rw [he]
      _ = 0 := by rw [← mul_assoc, show i*y=0 from s.rem_y, zero_mul]
  exact (sub_eq_zero.mp h₀).symm


theorem Pair.preserve {u v : B} (s : Pair 1 1 x y)
    (t : Pair (rem 1 x y) (rem 1 y x) u v) (ha : a * rem 1 x y = 0)
    (he : a*y*a = a) : a * rem 1 (x+u) (y+v) = 0 ∧ a*(y+v)*a = a := by
  have hv : a*v = 0 := by rw [← t.ey, ← mul_assoc, ha, zero_mul]
  constructor
  · rw [s.add_rem t, rem, mul_sub, ha, ← mul_assoc, hv, zero_mul, sub_zero]
  · rw [mul_add, hv, add_zero, he]

theorem complete_pair (F : Type*) [Field F] [Algebra F B] [Module.Finite F B]
    [IsSemisimpleRing B] {x y : B} (s : Pair 1 1 x y) (ha : a * rem 1 x y = 0)
    (he : a*y*a = a) : ∃ r t : B, t*r = 1 ∧ r*t = 1 ∧ a*t*a = a := by
  by_cases h : Terminal 1 1 x y
  · have hi := terminal_inverse F s h
    exact ⟨x,y,hi,reverse_inverse F hi,he⟩
  unfold Terminal at h
  push Not at h
  obtain ⟨w,hw⟩ := h
  let u := rem 1 y x * w * rem 1 x y
  have h₁ : rem 1 y x * u = u := by
    rw [show u = _ from rfl, ← mul_assoc, ← mul_assoc, s.flip.rem_idem.eq]
  have h₂ : u * rem 1 x y = u := by rw [show u = _ from rfl, mul_assoc, s.rem_idem.eq]
  obtain ⟨z,hz⟩ := inner_inverse u
  have t := Pair.of_inner s.rem_idem s.flip.rem_idem h₁ h₂ hz
  obtain ⟨ha',he'⟩ := s.preserve t ha he
  exact complete_pair F (s.add t) ha' he'
termination_by finrank F (fixed F (rem 1 x y))
decreasing_by exact s.rank_drop F t hw

end Cut

def corrected (a b z : B) := a + (1-a*b)*z

theorem corrected_unit (a b x y : B) (hxy : x*y = 1) (hyx : y*x = 1) (ha : a*y*a = a) :
    IsUnit (corrected a b ((1-a*y)*x)) := by
  have h₀ : (1-a*y)*a = 0 := by rw [sub_mul, one_mul, ha, sub_self]
  have hn : IsNilpotent (a*b*(1-a*y)) := by
    refine ⟨2, ?_⟩
    rw [pow_two, mul_assoc, ← mul_assoc (1-a*y), ← mul_assoc (1-a*y), h₀,
      zero_mul, zero_mul, mul_zero]
  have he : corrected a b ((1-a*y)*x) * y = 1 - a*b*(1-a*y) := by
    rw [corrected, add_mul, mul_assoc (1-a*b), mul_assoc (1-a*y), hxy, mul_one,
      sub_mul, one_mul, ← add_sub_assoc, add_sub_cancel]
  have hu : IsUnit (corrected a b ((1-a*y)*x) * y) := he.symm ▸ hn.isUnit_one_sub
  have hx : IsUnit x := ⟨⟨x,y,hxy,hyx⟩,rfl⟩
  have h := hu.mul hx
  rwa [mul_assoc, hyx, mul_one] at h

theorem unit_of_residue (F : Type*) [Field F] [Algebra F B] [Module.Finite F B] {a : B}
    (h : IsUnit (Ideal.Quotient.mk (Ring.jacobson B) a)) : IsUnit a := by
  let := IsArtinianRing.of_finite F B
  obtain ⟨v,hv⟩ := h
  obtain ⟨b,hb⟩ := (Ideal.Quotient.mk_surjective (I := Ring.jacobson B)) (v⁻¹ : _ˣ).val
  have hk : a*b - 1 ∈ Ring.jacobson B := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_one, ← hv, hb,
      Units.mul_inv, sub_self]
  have hu := (Radical.nilpotent_of_mem_jacobson hk).isUnit_one_add
  rw [add_sub_cancel] at hu
  obtain ⟨u,hu⟩ := hu
  have he : a * (b * (↑u⁻¹ : B)) = 1 := by rw [← mul_assoc, ← hu, Units.mul_inv]
  exact ⟨⟨a,_,he,Cut.reverse_inverse F he⟩,rfl⟩


theorem stable_range_one (F : Type*) [Field F] [Algebra F B] [Module.Finite F B] (a : B) :
    ∃ z : B, ∀ b, IsUnit (corrected a b z) := by
  let := IsArtinianRing.of_finite F B
  let π := Ideal.Quotient.mk (Ring.jacobson B)
  obtain ⟨v,hv⟩ := inner_inverse (π a)
  have s := Cut.Pair.of_inner IsIdempotentElem.one IsIdempotentElem.one
    (one_mul _) (mul_one _) hv
  obtain ⟨x,y,hx,hy,he⟩ := Cut.complete_pair F s s.x_rem s.xyx
  obtain ⟨z,hz⟩ := (Ideal.Quotient.mk_surjective (I := Ring.jacobson B)) ((1 - π a*y)*x)
  refine ⟨z, fun b => ?_⟩
  apply unit_of_residue F
  rw [corrected, map_add, map_mul, map_sub, map_one, map_mul, hz]
  exact corrected_unit _ _ _ _ hy hx he

end GI.FiniteAlgebra
