module

public import GITheory.Auxiliary.SingleExponential.Components.Ideals.Match
public import GIReduce.Algebra.Finite.CutLoop

@[expose] public section

/-!
# A physical unit comparing equal-rank idempotents

Run the partial-inverse algorithm on the two idempotents and on
their complements. The two pairs occupy disjoint corners. Their
sum is a unit intertwining the original pair of idempotents.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Ideals

open Module

variable {F A B : Type*} [Field F] [Ring A] [Ring B] [Algebra F A] [Algebra F B]

open GI.FiniteAlgebra GI.FiniteAlgebra.Cut

variable {e f x y u v : A}

theorem add_inverse (a : Pair e f x y) (b : Pair (1-e) (1-f) u v)
    (h : x*y = f) (k : u*v = 1-f) : (x+u)*(y+v) = 1 := by
  have t : e*v = 0 := by
    have z := b.ey
    rwa [sub_mul,one_mul,sub_eq_self] at z
  have s : u*e = 0 := by
    have z := b.xe
    rwa [mul_sub,mul_one,sub_eq_self] at z
  have l : x*v = 0 := by rw [← a.xe,mul_assoc,t,mul_zero]
  have r : u*y = 0 := by rw [← a.ey,← mul_assoc,s,zero_mul]
  rw [add_mul,mul_add,mul_add,l,r,h,k,add_zero,zero_add,add_sub_cancel]

variable [IsSimpleRing A] [IsSemisimpleRing A] [FiniteDimensional F A]
    [DecidableEq A] [DecidableEq F] (c : Coordinates F A) (d : Hand)
    (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (h : finrank F (fixed F d e) = finrank F (fixed F d f))

include he hf h in
theorem matched :
    (finish c e f).2 * (finish c e f).1 = e ∧ (finish c e f).1 * (finish c e f).2 = f :=
  match_equal F d (finish_correct c he hf).1 (finish_correct c he hf).2 h

include he hf h in
theorem matched' :
    (finish c (1-e) (1-f)).2 * (finish c (1-e) (1-f)).1 = 1-e ∧
    (finish c (1-e) (1-f)).1 * (finish c (1-e) (1-f)).2 = 1-f := by
  apply matched c d he.one_sub hf.one_sub
  have a := complement F d he
  have b := complement F d hf
  omega

def compare : Aˣ where
  val := (finish c e f).1 + (finish c (1-e) (1-f)).1
  inv := (finish c e f).2 + (finish c (1-e) (1-f)).2
  val_inv := add_inverse (finish_correct c he hf).1 (finish_correct c he.one_sub hf.one_sub).1
    (matched c d he hf h).2 (matched' c d he hf h).2
  inv_val := add_inverse (finish_correct c he hf).1.flip
    (finish_correct c he.one_sub hf.one_sub).1.flip
    (matched c d he hf h).1 (matched' c d he hf h).1

theorem intertwines : (compare c d he hf h).val * e = f * (compare c d he hf h).val := by
  have a := (finish_correct c he hf).1
  have b := (finish_correct c he.one_sub hf.one_sub).1
  have l := b.xe
  have r := b.fx
  rw [mul_sub,mul_one,sub_eq_self] at l
  rw [sub_mul,one_mul,sub_eq_self] at r
  rw [compare,add_mul,mul_add,a.xe,a.fx,l,r]

end GI.Auxiliary.SingleExponential.Components.Ideals
