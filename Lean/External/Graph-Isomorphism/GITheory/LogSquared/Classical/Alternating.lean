module

public import GITheory.LogSquared.Classical.AmbientForm

@[expose] public section

/-!
# The two alternating commutator pairings

In odd characteristic choose the detected central parameter to be
two. In characteristic two write a symmetric matrix by its two
diagonal entries and its upper off-diagonal entry, in that order.
-/

namespace GI.LogSquared.Classical.Twist.Data
open Multiplicative

structure Alternating (F V : Type) [Field F] [AddCommGroup V] where
  value : V →+ V →+ F
  alt : ∀ x, value x x = 0
  unit : ∀ x : V, x ≠ 0 → ∃ y, value y x = 1

namespace Alternating

variable {F V : Type} [Field F] [AddCommGroup V] (b : Alternating F V)

theorem skew (x y : V) : b.value x y = -b.value y x := by
  have h := b.alt (x+y)
  rw [map_add b.value,AddMonoidHom.add_apply,map_add,map_add,b.alt,b.alt,zero_add,add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

theorem odd_hit (x : V) (hx : x ≠ 0) :
    ∃ y, ofAdd (b.value y x - b.value x y) = ofAdd (2 : F) := by
  obtain ⟨y,hy⟩ := b.unit x hx
  refine ⟨y,?_⟩
  rw [b.skew x y,hy,sub_neg_eq_add,one_add_one_eq_two]

def evenForm : V × V →+ V × V →+ F × F × F where
  toFun u :=
    { toFun := fun v => (b.value u.1 v.1,b.value u.2 v.2,b.value u.2 v.1)
      map_zero' := by simp
      map_add' := fun v w => by simp }
  map_zero' := by ext <;> simp
  map_add' := fun u v => by ext <;> simp

theorem symmetric [CharP F 2] (x y : V) : b.value x y = b.value y x := by
  have h : (2 : F) = 0 := by simpa using CharP.cast_eq_zero F 2
  rw [b.skew]
  exact neg_eq_of_add_eq_zero_right (by rw [← two_mul,h,zero_mul])

theorem even_hit [CharP F 2] (x : V × V) (hx : x ≠ 0) :
    ∃ y, ofAdd (b.evenForm y x - b.evenForm x y) = ofAdd ((0,0,1) : F × F × F) := by
  obtain ⟨u,v⟩ := x
  by_cases hu : u = 0
  · have hv : v ≠ 0 := fun he => hx (Prod.ext hu he)
    obtain ⟨w,hw⟩ := b.unit v hv
    refine ⟨(-w,0),?_⟩
    simp [evenForm,hu,b.symmetric v w,hw]
  obtain ⟨w,hw⟩ := b.unit u hu
  refine ⟨(0,w),?_⟩
  simp [evenForm,b.symmetric v w,hw]

end Alternating
end GI.LogSquared.Classical.Twist.Data
