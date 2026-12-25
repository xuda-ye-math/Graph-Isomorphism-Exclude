module

public import GITheory.Group.Orthogonal.Projective

@[expose] public section

/-!
# One hyperbolic plane in the orthogonal family

The chart uses the first isotropic axis as its point at infinity.
The quadratic form on the complementary space has nondegenerate polar
form. The low-dimensional split plane and small binary groups are
handled separately from this chart.
-/

namespace GI.Height.OuterBudget.Quad

open GI.Orthogonal

variable {F Z : Type*} [Field F] [AddCommGroup Z] [Module F Z]

abbrev Omega (R : QuadraticForm F Z) : Subgroup (Model F Z ≃ₗ[F] Model F Z) :=
  ⁅group (form R),group (form R)⁆

structure Regular (R : QuadraticForm F Z) : Prop where
  nondeg : R.polarBilin.Nondegenerate
  nontrivial : 1 ≤ Module.finrank F Z
  size : 3 ≤ Nat.card F ∨ 5 ≤ Module.finrank F Z
  two : Module.finrank F Z = 2 → ∀ v, R v = 0 → v = 0

def left (F Z : Type*) [Field F] [AddCommGroup Z] : Model F Z := ((1,0),0)

def right (F Z : Type*) [Field F] [AddCommGroup Z] : Model F Z := ((0,1),0)

def point (R : QuadraticForm F Z) (v : Z) : Model F Z := ((-R v,1),v)

variable {R : QuadraticForm F Z}

theorem Regular.radical (hr : Regular R) : R.radical = ⊥ := by
  apply bot_unique
  intro x hx
  exact hr.nondeg.1 x (fun y => LinearMap.congr_fun hx.2 y)

theorem preserve (a : Omega R) (x : Model F Z) : form R (a.val x) = form R x :=
  (mem_group _ _).mp (Subgroup.commutator_le_self _ a.property) _

theorem mul_apply (a b : Omega R) (x : Model F Z) : (a*b).val x = a.val (b.val x) := rfl

@[simp] theorem point_zero (R : QuadraticForm F Z) : point R 0 = right F Z := by
  simp [point,right]

@[simp] theorem form_point (R : QuadraticForm F Z) (v : Z) : form R (point R v) = 0 := by
  simp [form,point]

theorem shear_right (R : QuadraticForm F Z) (v : Z) :
    shear R v 1 (right F Z) = point R v := by
  simp [shear_apply,move,point,right]

theorem shear_left (R : QuadraticForm F Z) (v : Z) : shear R v 1 (left F Z) = left F Z := by
  simp [shear_apply,move,left]

end GI.Height.OuterBudget.Quad
