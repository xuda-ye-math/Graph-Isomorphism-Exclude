module

public import GITheory.Group.Height.Outer.Orthogonal.Axis.Opposite
public import GITheory.Group.Height.Outer.Orthogonal.Axis.Transitive
public import Mathlib.Algebra.Group.Subgroup.Pointwise

@[expose] public section

/-!
# Opposite axes and the affine chart

Choose one derived isometry interchanging the two axes. The stabilizer
of the ordered pair acts on the translations through the first axis.
The chart of opposite points starts at the second axis.
-/

noncomputable section

namespace GI.Height.OuterBudget.Quad

open GI.Orthogonal QuadraticMap
open scoped Pointwise

variable {F Z T : Type*} [Field F] [AddCommGroup Z] [Module F Z] [Group T]
    [Finite F] [Finite Z] {R : QuadraticForm F Z} (hr : Regular R)

include hr in
theorem flip_exists : ∃ g : Omega R, ∃ c d : F, c ≠ 0 ∧ d ≠ 0 ∧
    g.val (left F Z) = c • right F Z ∧ g.val (right F Z) = d • left F Z := by
  obtain ⟨g,c,d,hc,hd,he,hf⟩ := pair_transitive hr (right F Z) (left F Z)
    (by simp [form,right]) (by simp [form,left]) (by simp [modelQ_polar,right,left])
  exact ⟨g,c⁻¹,d⁻¹,inv_ne_zero hc,inv_ne_zero hd,
    by rw [he,inv_smul_smul₀ hc],by rw [hf,inv_smul_smul₀ hd]⟩

def flip := Classical.choose (flip_exists hr)

theorem flip_left : ∃ c : F, c ≠ 0 ∧ (flip hr).val (left F Z) = c • right F Z := by
  obtain ⟨c,_,hc,_,he,_⟩ := Classical.choose_spec (flip_exists hr)
  exact ⟨c,hc,he⟩

theorem flip_right : ∃ d : F, d ≠ 0 ∧ (flip hr).val (right F Z) = d • left F Z := by
  obtain ⟨_,d,_,hd,_,he⟩ := Classical.choose_spec (flip_exists hr)
  exact ⟨d,hd,he⟩

variable (q : Omega R →* T)

def other : Subgroup T := AxisRoot hr q (flip hr)

def pair : Subgroup (MulAut T) :=
  MulAction.stabilizer (MulAut T) (translations hr q) ⊓
    MulAction.stabilizer (MulAut T) (other hr q)

theorem mem_pair (a : MulAut T) : a ∈ pair hr q ↔
    (translations hr q).map a.toMonoidHom = translations hr q ∧
    (other hr q).map a.toMonoidHom = other hr q := Iff.rfl

def affine (x : Z) : Subgroup T := AxisRoot hr q (shift hr x * flip hr)

theorem affine_eq (x : Z) :
    affine hr q x = (other hr q).map (MulAut.conj (q (shift hr x))).toMonoidHom :=
  axisRoot_mul _ _ _ _

theorem affine_point (x : Z) :
    ∃ c : F, c ≠ 0 ∧ (shift hr x * flip hr).val (left F Z) = c • point R x := by
  obtain ⟨c,hc,he⟩ := flip_left hr
  exact ⟨c,hc,by rw [mul_apply,he,map_smul,shift_right]⟩

end GI.Height.OuterBudget.Quad
