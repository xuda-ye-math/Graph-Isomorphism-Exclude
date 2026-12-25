module

public import GITheory.Algebra.Finite.Cuts

@[expose] public section

/-!
# A finite-ring cancellation test for the terminal cut

Write `i=e−yx` and `j=f−xy`. If `j B i=0` and a unit `a` satisfies
`ae=fa`, then the endomaps `w ↦ yaw` on `e B i` and `w ↦ way` on
`j B f` are injective. Their images are killed on the residual side by
`i` and `j` respectively. Finiteness makes the maps surjective, so the
two residual idempotents square to zero and vanish. This proves rejection
without comparing ranks in unknown simple blocks.
-/

namespace GI.FiniteAlgebra.Cut

variable {B : Type*} [Ring B] {e f x y a : B}

def Conjugate (e f : B) : Prop := ∃ a : B, IsUnit a ∧ a * e = f * a

def Terminal (e f x y : B) : Prop := ∀ w, rem f y x * w * rem e x y = 0

namespace Pair

theorem source_cancel [Finite B] (s : Pair e f x y) (h : Terminal e f x y)
    (ha : IsUnit a) (he : a * e = f * a) : rem e x y = 0 := by
  let i := rem e x y
  let j := rem f y x
  let W := {w : B // e*w = w ∧ w*i = w}
  let T : W → W := fun w => ⟨y*(a*w.val), by rw [← mul_assoc, s.ey],
    by rw [mul_assoc, mul_assoc, w.property.2]⟩
  have ht (w : W) : x * (T w).val = a * w.val := by
    have hz : j * (a*w.val) = 0 := by
      have hv : j * (a*w.val) * i = 0 := h _
      rwa [mul_assoc, mul_assoc, w.property.2] at hv
    rw [show j = f-x*y from rfl, sub_mul, ← mul_assoc f a w.val, ← he,
      mul_assoc a e w.val, w.property.1, sub_eq_zero] at hz
    change x * (y * (a*w.val)) = _
    rw [← mul_assoc, ← hz]
  have hinj : Function.Injective T := by
    intro w v hw
    apply Subtype.ext
    apply ha.mul_left_cancel
    rw [← ht w, ← ht v, hw]
  obtain ⟨w, hw⟩ := Finite.surjective_of_injective hinj
    (⟨i,s.left_rem,s.rem_idem⟩ : W)
  have hh : y * (a*w.val) = i := congrArg Subtype.val hw
  have hz : i * i = 0 := by
    calc
      i*i = i * (y * (a*w.val)) := by rw [hh]
      _ = 0 := by rw [← mul_assoc, s.rem_y, zero_mul]
  exact (show i*i=i from s.rem_idem).symm.trans hz

theorem target_cancel [Finite B] (s : Pair e f x y) (h : Terminal e f x y)
    (ha : IsUnit a) (he : a * e = f * a) : rem f y x = 0 := by
  let i := rem e x y
  let j := rem f y x
  let W := {w : B // j*w = w ∧ w*f = w}
  let T : W → W := fun w => ⟨w.val*a*y, by rw [← mul_assoc, ← mul_assoc, w.property.1],
    by rw [mul_assoc, s.yf]⟩
  have ht (w : W) : (T w).val * x = w.val*a := by
    have hz : w.val*a*i = 0 := by
      have hv : j * (w.val*a) * i = 0 := h _
      rwa [← mul_assoc j w.val a, w.property.1] at hv
    rw [show i = e-y*x from rfl, mul_sub, mul_assoc w.val a e, he,
      ← mul_assoc w.val f a, w.property.2, sub_eq_zero] at hz
    change w.val*a*y*x = _
    rw [mul_assoc (w.val*a), ← hz]
  have hinj : Function.Injective T := by
    intro w v hw
    apply Subtype.ext
    apply ha.mul_right_cancel
    rw [← ht w, ← ht v, hw]
  obtain ⟨w, hw⟩ := Finite.surjective_of_injective hinj
    (⟨j,s.flip.rem_idem,s.flip.rem_right⟩ : W)
  have hh : w.val*a*y = j := congrArg Subtype.val hw
  have hz : j*j = 0 := by
    calc
      j*j = w.val*a*y*j := by rw [hh]
      _ = 0 := by rw [mul_assoc, s.flip.x_rem, mul_zero]
  exact (show j*j=j from s.flip.rem_idem).symm.trans hz

theorem squares_zero (s : Pair e f x y) (hef : e*f = 0) : x*x = 0 := by
  calc
    x*x = x*e*(f*x) := by rw [s.xe, s.fx]
    _ = 0 := by rw [← mul_assoc, mul_assoc x e f, hef, mul_zero, zero_mul]

theorem completion (s : Pair e f x y) (hs : e+f = 1)
    (hi : rem e x y = 0) (hj : rem f y x = 0) :
    IsUnit (x+y) ∧ (x+y)*e = f*(x+y) ∧ (x+y)*(x+y) = 1 := by
  have hf : f = 1-e := eq_sub_of_add_eq' hs
  have hef : e*f = 0 := by rw [hf, mul_sub, mul_one, s.ee, sub_self]
  have hfe : f*e = 0 := by rw [hf, sub_mul, one_mul, s.ee, sub_self]
  have h₁ : y*e = 0 := by rw [← s.yf, mul_assoc, hfe, mul_zero]
  have h₂ : f*y = 0 := by rw [← s.ey, ← mul_assoc, hfe, zero_mul]
  have hx : (x+y)*(x+y) = 1 := by
    rw [add_mul, mul_add, mul_add, s.squares_zero hef, s.flip.squares_zero hfe, zero_add,
      add_zero, ← (sub_eq_zero.mp hi : e = y*x), ← (sub_eq_zero.mp hj : f = x*y),
      add_comm, hs]
  exact ⟨⟨⟨x+y,x+y,hx,hx⟩, rfl⟩, by rw [add_mul, mul_add, s.xe, s.fx, h₁, h₂], hx⟩

theorem decision [Finite B] (s : Pair e f x y) (hs : e+f = 1) (h : Terminal e f x y) :
    Conjugate e f ↔ rem e x y = 0 ∧ rem f y x = 0 := by
  constructor
  · rintro ⟨a,ha,he⟩
    exact ⟨s.source_cancel h ha he, s.target_cancel h ha he⟩
  · rintro ⟨hi,hj⟩
    have h' := s.completion hs hi hj
    exact ⟨x+y,h'.1,h'.2.1⟩

end Pair
end GI.FiniteAlgebra.Cut
