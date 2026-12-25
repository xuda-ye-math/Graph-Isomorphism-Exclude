module

public import GITheory.Group.Height.Outer.Orthogonal.Axis.Membership

@[expose] public section

/-!
# The unipotent translation group at the first axis

All translations lie in the derived isometry group. Their vector
parameter turns the product into addition, also after passage to any
central quotient.
-/

namespace GI.Height.OuterBudget.Quad

open GI.Orthogonal

variable {F Z T : Type*} [Field F] [AddCommGroup Z] [Module F Z] [Group T]
    [Finite F] [Finite Z] {R : QuadraticForm F Z} (hr : Regular R)

def shift (x : Z) : Omega R := ⟨shear R x 1, shift_mem hr x⟩

theorem shift_val (x : Z) : (shift hr x).val = shear R x 1 := rfl

theorem shift_apply (x : Z) (v : Model F Z) : (shift hr x).val v = move R x 1 v := rfl

theorem shift_add (x y : Z) : shift hr (x+y) = shift hr x * shift hr y :=
  Subtype.ext (shear_sum R x y)

@[simp] theorem shift_zero : shift hr 0 = 1 := Subtype.ext (shear_origin R)

theorem shift_neg (x : Z) : shift hr (-x) = (shift hr x)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← shift_add,neg_add_cancel,shift_zero])

theorem shift_injective : Function.Injective (shift hr) :=
  fun _ _ h => shear_inj R (congrArg Subtype.val h)

theorem shift_left (x : Z) : (shift hr x).val (left F Z) = left F Z := shear_left _ _

theorem shift_right (x : Z) : (shift hr x).val (right F Z) = point R x := shear_right _ _

theorem shift_point (x y : Z) : (shift hr x).val (point R y) = point R (x+y) := shear_point _ _ _

def translations (q : Omega R →* T) : Subgroup T where
  carrier := {t | ∃ x, q (shift hr x) = t}
  one_mem' := ⟨0,by rw [shift_zero,map_one]⟩
  mul_mem' := by
    rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
    exact ⟨x+y,by rw [shift_add,map_mul]⟩
  inv_mem' := by
    rintro _ ⟨x,rfl⟩
    exact ⟨-x,by rw [shift_neg,map_inv]⟩

theorem mem_translations (q : Omega R →* T) (t : T) :
    t ∈ translations hr q ↔ ∃ x, q (shift hr x) = t := Iff.rfl

abbrev H := translations hr (MonoidHom.id (Omega R))

theorem mem_H (g : Omega R) : g ∈ H hr ↔ ∃ x, shift hr x = g := Iff.rfl

theorem map_H (q : Omega R →* T) : (H hr).map q = translations hr q := by
  ext t
  constructor
  · rintro ⟨g,⟨x,rfl⟩,rfl⟩
    exact ⟨x,rfl⟩
  rintro ⟨x,rfl⟩
  exact ⟨_,⟨x,rfl⟩,rfl⟩

end GI.Height.OuterBudget.Quad
