module

public import GITheory.Auxiliary.SingleExponential.Components.Ideals.Transfer
public import GITheory.Auxiliary.SingleExponential.Components.Layer
public import GITheory.Auxiliary.SingleExponential.Components.Rank
public import GITheory.Auxiliary.SingleExponential.Components.Conjugate

@[expose] public section

/-!
# A uniform endpoint of a rectangle

On the right use the right annihilator. On the left use the left
annihilator. The underlying action on either corner is conjugation
by the selected physical lift.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Aggregate

open GI.Auxiliary.Residue Ideals Module

variable {F G W : Type*} [Field F] [Group G] [Ring W] [Algebra F W]
    (P R : Family F G W) (d : Hand)

def vertex : Family F G W := match d with
  | .right => P
  | .left => R

def label (z : Address P R) : (vertex P R d).Center := by
  cases d
  · exact z.2
  · exact z.1

def unit (d : Hand) (p r : Wˣ) : Wˣ := match d with
  | .right => p
  | .left => r

variable {P R} {g : G} {p r : Wˣ} {x y : W}

theorem allowed (h : Pass P R x y g p r) : (vertex P R d).allows g (unit d p r) := by
  cases d
  · exact h.right
  · exact h.left

theorem preserves {V : Submodule F W} (h : Invariant P R V) {z : Address P R}
    (hx : x ∈ piece P R V z) (a : (vertex P R d).coeff) :
    act d x a.val ∈ piece P R V z := by
  cases d
  · exact h.right_piece _ _ hx _ a.property
  · exact h.left_piece _ _ hx _ a.property

theorem identity {V : Submodule F W} {z : Address P R} (hx : x ∈ piece P R V z) :
    act d x (label P R d z).val.val = x := by
  cases d
  · exact hx.2.1
  · exact hx.2.2

theorem annihilator (h : Pass P R x y g p r) (a : W) :
    act d y a = 0 ↔ act d x ((unit d p r).val * a * ((unit d p r)⁻¹).val) = 0 := by
  cases d
  · change y * a = 0 ↔ x * (p.val * a * (p⁻¹).val) = 0
    rw [← mul_assoc,← mul_assoc,h.eq,mul_assoc r.val]
    simp only [Units.mul_right_eq_zero,Units.mul_left_eq_zero]
  · change a * y = 0 ↔ r.val * a * (r⁻¹).val * x = 0
    have e : (r⁻¹).val * x = y * (p⁻¹).val := by
      rw [← (Pass.eq_iff _ _).mp h.eq,mul_assoc,Units.mul_inv,mul_one]
    rw [mul_assoc,e,← mul_assoc,mul_assoc r.val]
    simp only [Units.mul_right_eq_zero,Units.mul_left_eq_zero]

variable [Finite W]

theorem equivariant (P R : Family F G W) (z : Address P R) (g : G) :
    label P R d ((motion P R).act z g) = (vertex P R d).labels.act (label P R d z) g := by
  cases d <;> rfl

theorem transports {i j : (vertex P R d).Center} (e : (vertex P R d).labels.act i g = j)
    (h : Pass P R x y g p r) (a : Corner j) :
    act d y a.val.val = 0 ↔
      act d x (carry ((vertex P R d).motion.pull e)
        ((vertex P R d).correction i (allowed d h)) a).val.val = 0 := by
  rw [annihilator d h]
  exact congrArg (fun z => act d x z = 0) ((vertex P R d).bring_val e (allowed d h) a).symm
    |>.to_iff

end GI.Auxiliary.SingleExponential.Components.Aggregate
