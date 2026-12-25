module

public import GITheory.Position.Orbits
public import GITheory.Algebra.Finite.InnerLabels

@[expose] public section

/-!
# Genuine actions covering lifts modulo units

A section with a unit-valued multiplication defect gives a group acting on the
ambient ring. The projection remembers the original group element. Its kernel
acts by coefficients in the distinguished subring. No choice of a section is
needed in the intermediate arguments.
-/

namespace GI.Position

structure LiftCover (E S R : Type*) [Group E] [Group S] [Ring R] where
  q : E →* S
  onto : Function.Surjective q
  act : E →* R
  B : Subring R
  normalizes : ∀ g : E, ∀ b : B, act g * (b : R) * act g⁻¹ ∈ B
  kernel : ∀ g : E, q g = 1 → act g ∈ B
  realizes : ∀ u : Bˣ, ∃ g : E, q g = 1 ∧ act g = ((u : B) : R)

namespace LiftCover

variable {E S R : Type*} [Group E] [Group S] [Ring R] (M : LiftCover E S R)

/-- Additive generation already includes the coefficients on the right. -/
def span (L : Subgroup S) : AddSubgroup R :=
  AddSubgroup.closure {x | ∃ g : E, M.q g ∈ L ∧ ∃ b : M.B, x = M.act g * (b : R)}

theorem term {L : Subgroup S} {g : E} (hg : M.q g ∈ L) (b : M.B) :
    M.act g * (b : R) ∈ M.span L :=
  AddSubgroup.subset_closure ⟨g,hg,b,rfl⟩

theorem span_induction {L : Subgroup S} {p : R → Prop}
    (term : ∀ g : E, M.q g ∈ L → ∀ b : M.B, p (M.act g * (b : R)))
    (zero : p 0) (add : ∀ x y, p x → p y → p (x+y))
    (neg : ∀ x, p x → p (-x)) {x : R} (hx : x ∈ M.span L) : p x := by
  induction hx using AddSubgroup.closure_induction with
  | mem _ h => obtain ⟨g,h,b,rfl⟩ := h; exact term g h b
  | zero => exact zero
  | add x y _ _ hx hy => exact add x y hx hy
  | neg x _ hx => exact neg x hx

@[simp] theorem cancel (g : E) : M.act g * M.act g⁻¹ = 1 := by
  rw [← map_mul, mul_inv_cancel, map_one]

@[simp] theorem cancel' (g : E) : M.act g⁻¹ * M.act g = 1 := by
  rw [← map_mul, inv_mul_cancel, map_one]

theorem left_cancel (g : E) (x : R) : M.act g * (M.act g⁻¹ * x) = x := by
  rw [← mul_assoc, M.cancel, one_mul]

theorem right_cancel (g : E) (x : R) : x * M.act g * M.act g⁻¹ = x := by
  rw [mul_assoc, M.cancel, mul_one]

def conjugate (g : E) (b : M.B) : M.B := ⟨_,M.normalizes g b⟩

theorem conjugate_def (g : E) (b : M.B) :
    (M.conjugate g b : R) = M.act g * (b : R) * M.act g⁻¹ := rfl

theorem conjugate_one (b : M.B) : M.conjugate 1 b = b := by
  apply Subtype.ext
  simp [conjugate_def]

theorem conjugate_mul (g h : E) (b : M.B) :
    M.conjugate (g*h) b = M.conjugate g (M.conjugate h b) := by
  apply Subtype.ext
  simp only [conjugate_def, mul_inv_rev, map_mul, mul_assoc]

theorem left_cancel' (g : E) (x : R) : M.act g⁻¹ * (M.act g * x) = x := by
  rw [← mul_assoc, M.cancel', one_mul]

def auto (g : E) : M.B ≃+* M.B where
  toFun := M.conjugate g
  invFun := M.conjugate g⁻¹
  left_inv b := by rw [← M.conjugate_mul, inv_mul_cancel, M.conjugate_one]
  right_inv b := by rw [← M.conjugate_mul, mul_inv_cancel, M.conjugate_one]
  map_mul' b c := by
    apply Subtype.ext
    simp only [conjugate_def, Subring.coe_mul, mul_assoc, M.left_cancel']
  map_add' b c := by
    apply Subtype.ext
    simp only [conjugate_def, Subring.coe_add, mul_add, add_mul]

theorem slide (g : E) (b : M.B) :
    (b : R) * M.act g = M.act g * (M.conjugate g⁻¹ b : R) := by
  rw [conjugate_def, inv_inv, ← mul_assoc, M.left_cancel]

end LiftCover
end GI.Position
