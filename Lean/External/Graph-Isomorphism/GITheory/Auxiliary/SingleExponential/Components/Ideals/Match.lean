module

public import GITheory.Auxiliary.SingleExponential.Components.Ideals.Side
public import GITheory.Algebra.Finite.Cancellation

@[expose] public section

/-!
# Matching projections of equal one-sided rank

A terminal cut in a simple algebra exhausts at least one projection.
If the two fixed spaces have equal dimension, the partial inverse
on that space has full image and hence exhausts the other projection.
This works for either one-sided rank.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Ideals

open Module

variable {F A B : Type*} [Field F] [Ring A] [Ring B] [Algebra F A] [Algebra F B]

open GI.FiniteAlgebra.Cut

variable (F) (d : Hand) {e f x y : A}

def action (a : A) : A →ₗ[F] A := match d with
  | .right => LinearMap.mulLeft F a
  | .left => LinearMap.mulRight F a

def fixed (a : A) := LinearMap.ker (action F d a - LinearMap.id)

theorem mem_fixed (a z : A) : z ∈ fixed F d a ↔ act d a z = z := by
  rw [fixed,LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.id_apply,sub_eq_zero]
  cases d <;> rfl

theorem self (he : IsIdempotentElem e) : e ∈ fixed F d e := by
  rw [mem_fixed]
  cases d <;> exact he.eq

theorem range_action (he : IsIdempotentElem e) :
    LinearMap.range (action F d e) = fixed F d e := by
  ext z
  rw [mem_fixed]
  constructor
  · rintro ⟨z,rfl⟩
    cases d
    · change e * (e * z) = e * z
      rw [← mul_assoc,he.eq]
    · change z * e * e = z * e
      rw [mul_assoc,he.eq]
  · intro h
    refine ⟨z,?_⟩
    cases d <;> exact h

theorem ker_action (e : A) : LinearMap.ker (action F d e) = fixed F d (1-e) := by
  ext z
  rw [LinearMap.mem_ker,mem_fixed]
  cases d
  · change e * z = 0 ↔ (1-e) * z = z
    rw [sub_mul,one_mul,sub_eq_self]
  · change z * e = 0 ↔ z * (1-e) = z
    rw [mul_sub,mul_one,sub_eq_self]

variable [FiniteDimensional F A]

theorem complement (he : IsIdempotentElem e) :
    finrank F (fixed F d e) + finrank F (fixed F d (1-e)) = finrank F A := by
  rw [← range_action F d he,← ker_action]
  exact LinearMap.finrank_range_add_finrank_ker _

omit [FiniteDimensional F A] in
private def move (x y : A) : A →ₗ[F] A := match d with
  | .right => LinearMap.mulLeft F x
  | .left => LinearMap.mulRight F y

omit [FiniteDimensional F A] in
private theorem compose (x y z : A) :
    move F d y x (move F d x y z) = act d (y*x) z := by
  cases d
  · exact (mul_assoc y x z).symm
  · exact mul_assoc z y x

private theorem exhaust (a : Pair e f x y)
    (h : finrank F (fixed F d e) = finrank F (fixed F d f)) (he : rem e x y = 0) :
    rem f y x = 0 := by
  let T := (move F d x y).comp (fixed F d e).subtype
  have t (z : fixed F d e) : move F d y x (T z) = z.val := by
    change move F d y x (move F d x y z.val) = _
    rw [compose,← (show e = y*x from sub_eq_zero.mp he)]
    exact (mem_fixed _ _ _ _).mp z.property
  have hi : Function.Injective T := fun z w hw => Subtype.ext (by rw [← t,hw,t])
  have hl : LinearMap.range T ≤ fixed F d f := by
    rintro _ ⟨z,rfl⟩
    rw [mem_fixed]
    change act d f (move F d x y z.val) = move F d x y z.val
    cases d
    · change f * (x*z.val) = x*z.val
      rw [← mul_assoc,a.fx]
    · change z.val*y*f = z.val*y
      rw [mul_assoc,a.yf]
  have hu : LinearMap.range T = fixed F d f := Submodule.eq_of_le_of_finrank_le hl
    ((LinearMap.finrank_range_of_inj hi).trans h).ge
  have hf : f ∈ LinearMap.range T := hu.symm ▸ self F d a.ff
  obtain ⟨z,hz⟩ := hf
  have b : act d (x*y) f = f := by rw [← compose F d y x,← hz,t]; rfl
  apply sub_eq_zero.mpr
  cases d
  · rw [act,mul_assoc,a.yf] at b
    exact b.symm
  · rw [act,← mul_assoc,a.fx] at b
    exact b.symm

theorem match_equal [IsSimpleRing A] (a : Pair e f x y) (t : Terminal e f x y)
    (h : finrank F (fixed F d e) = finrank F (fixed F d f)) : y*x = e ∧ x*y = f := by
  rcases prime t with hf | he
  · exact ⟨(sub_eq_zero.mp (exhaust F d a.flip h.symm hf)).symm,(sub_eq_zero.mp hf).symm⟩
  · exact ⟨(sub_eq_zero.mp he).symm,(sub_eq_zero.mp (exhaust F d a h he)).symm⟩

end GI.Auxiliary.SingleExponential.Components.Ideals
