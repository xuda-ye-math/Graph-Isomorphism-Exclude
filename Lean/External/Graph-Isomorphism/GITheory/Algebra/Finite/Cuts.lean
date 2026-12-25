module

public import GITheory.Algebra.Finite.Blocks

@[expose] public section

/-!
# Partial inverse pairs and disjoint cuts

A pair compares pieces of two idempotents. Its products are the matched
projections. The remainders are again idempotents, and a new match
inside them can be added to the old pair. Each nonzero cut strictly
decreases the dimension of a concrete fixed space.
-/

namespace GI.FiniteAlgebra.Cut

open Module

variable {B : Type*} [Ring B] {e f x y u v : B}

structure Pair (e f x y : B) : Prop where
  ee : e * e = e
  ff : f * f = f
  fx : f * x = x
  xe : x * e = x
  ey : e * y = y
  yf : y * f = y
  xyx : x * y * x = x
  yxy : y * x * y = y

def rem (e x y : B) := e - y*x

def inversePiece (e f x t : B) := (e*t*f)*x*(e*t*f)

namespace Pair

theorem flip (s : Pair e f x y) : Pair f e y x :=
  ⟨s.ff,s.ee,s.ey,s.yf,s.fx,s.xe,s.yxy,s.xyx⟩

theorem zero (he : IsIdempotentElem e) (hf : IsIdempotentElem f) : Pair e f 0 0 :=
  ⟨he,hf, mul_zero _,zero_mul _,mul_zero _,zero_mul _,mul_zero _,mul_zero _⟩

theorem of_inner (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (hfx : f*x = x) (hxe : x*e = x) {t : B} (ht : x*t*x = x) :
    Pair e f x (inversePiece e f x t) := by
  let w := e*t*f
  have hw : x*w*x = x := by
    rw [show w = e*t*f from rfl, ← mul_assoc x, ← mul_assoc x, hxe,
      mul_assoc (x*t), hfx, ht]
  have hew : e*w = w := by
    rw [show w = e*t*f from rfl, ← mul_assoc, ← mul_assoc, show e*e=e from he]
  have hwf : w*f = w := by
    rw [show w = e*t*f from rfl, mul_assoc, show f*f=f from hf]
  change Pair e f x (w*x*w)
  refine ⟨he,hf,hfx,hxe,?_,?_,?_,?_⟩
  · rw [← mul_assoc e (w*x) w, ← mul_assoc e w x, hew]
  · rw [mul_assoc, hwf]
  · rw [← mul_assoc x, ← mul_assoc x, hw, hw]
  · have hstep : w*x*w*x = w*x := by rw [mul_assoc w x w, mul_assoc w (x*w) x, hw]
    rw [hstep, ← mul_assoc (w*x) (w*x) w, ← mul_assoc (w*x) w x, hstep]

theorem ex (s : Pair e f x y) : e * (y*x) = y*x := by rw [← mul_assoc, s.ey]

theorem xe' (s : Pair e f x y) : (y*x) * e = y*x := by rw [mul_assoc, s.xe]

theorem idem (s : Pair e f x y) : IsIdempotentElem (y*x) :=
  show y*x*(y*x) = y*x by rw [← mul_assoc, s.yxy]

theorem left_rem (s : Pair e f x y) : e * rem e x y = rem e x y := by
  rw [rem, mul_sub, s.ee, s.ex]

theorem rem_right (s : Pair e f x y) : rem e x y * e = rem e x y := by
  rw [rem, sub_mul, s.ee, s.xe']

theorem rem_y (s : Pair e f x y) : rem e x y * y = 0 := by
  rw [rem, sub_mul, s.ey, s.yxy, sub_self]

theorem x_rem (s : Pair e f x y) : x * rem e x y = 0 := by
  rw [rem, mul_sub, s.xe, ← mul_assoc, s.xyx, sub_self]

theorem rem_idem (s : Pair e f x y) : IsIdempotentElem (rem e x y) := by
  change rem e x y * rem e x y = _
  conv_lhs => rhs; unfold rem
  rw [mul_sub, s.rem_right, ← mul_assoc, s.rem_y, zero_mul, sub_zero]

theorem rest_le (s : Pair e f x y) {a : B} (h : rem e x y * a = a) : e * a = a := by
  calc
    e*a = e*(rem e x y * a) := by rw [h]
    _ = a := by rw [← mul_assoc, s.left_rem, h]

theorem rest_le' (s : Pair e f x y) {a : B} (h : a * rem e x y = a) : a * e = a := by
  calc
    a*e = a*rem e x y * e := by rw [h]
    _ = a := by rw [mul_assoc, s.rem_right, h]

theorem cross (s : Pair e f x y) (t : Pair (rem e x y) (rem f y x) u v) :
    x*v = 0 ∧ u*y = 0 := by
  constructor
  · rw [← t.ey, ← mul_assoc, s.x_rem, zero_mul]
  · rw [← t.xe, mul_assoc, s.rem_y, mul_zero]

theorem sum_inner (s : Pair e f x y) (t : Pair (rem e x y) (rem f y x) u v) :
    (x+u)*(y+v)*(x+u) = x+u := by
  obtain ⟨hxv,huy⟩ := s.cross t
  obtain ⟨hyu,hvx⟩ := s.flip.cross t.flip
  rw [add_mul, mul_add x, mul_add u, hxv, huy, add_zero, zero_add, add_mul,
    mul_add, mul_add, s.xyx, t.xyx, mul_assoc x y u, hyu, mul_zero,
    mul_assoc u v x, hvx, mul_zero, add_zero, zero_add]

theorem add (s : Pair e f x y) (t : Pair (rem e x y) (rem f y x) u v) :
    Pair e f (x+u) (y+v) :=
  ⟨s.ee,s.ff, by rw [mul_add, s.fx, s.flip.rest_le t.fx],
    by rw [add_mul, s.xe, s.rest_le' t.xe],
    by rw [mul_add, s.ey, s.rest_le t.ey],
    by rw [add_mul, s.yf, s.flip.rest_le' t.yf], s.sum_inner t, s.flip.sum_inner t.flip⟩

theorem add_rem (s : Pair e f x y) (t : Pair (rem e x y) (rem f y x) u v) :
    rem e (x+u) (y+v) = rem (rem e x y) u v := by
  obtain ⟨hyu,hvx⟩ := s.flip.cross t.flip
  rw [rem, rem, rem, add_mul, mul_add, mul_add, hyu, hvx, add_zero, zero_add, sub_sub]

end Pair

variable (F : Type*) [Field F] [Algebra F B]

def fixed (e : B) : Submodule F B := LinearMap.ker (Algebra.lmul F B e - LinearMap.id)

theorem mem_fixed (e z : B) : z ∈ fixed F e ↔ e*z = z := by
  rw [fixed, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
  rfl

theorem Pair.fixed_strict (s : Pair e f x y) (hx : x ≠ 0) :
    fixed F (rem e x y) < fixed F e := by
  refine lt_of_le_not_ge (fun z h => (mem_fixed F _ _).mpr
    (s.rest_le ((mem_fixed F _ _).mp h))) ?_
  intro h
  have he := (mem_fixed F _ _).mp (h ((mem_fixed F _ _).mpr s.ey))
  rw [s.rem_y] at he
  exact hx (s.xyx.symm.trans (by rw [← he, mul_zero, zero_mul]))

theorem Pair.rank_drop [Module.Finite F B] (s : Pair e f x y)
    (t : Pair (rem e x y) (rem f y x) u v) (hu : u ≠ 0) :
    finrank F (fixed F (rem e (x+u) (y+v))) < finrank F (fixed F (rem e x y)) := by
  rw [s.add_rem t]
  exact Submodule.finrank_lt_finrank_of_lt (t.fixed_strict F hu)

end GI.FiniteAlgebra.Cut
