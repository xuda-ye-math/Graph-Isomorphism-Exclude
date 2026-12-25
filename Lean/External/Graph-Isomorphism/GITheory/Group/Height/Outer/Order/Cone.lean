module

public import GITheory.Group.Height.Outer.Orthogonal.Field.Coordinates
public import GITheory.Group.Height.Outer.Orthogonal.Axis.Boundary

@[expose] public section

/-!
# The singular cone in the ordered-pair action

An affine point is opposite the second axis precisely when its
parameter has nonzero quadratic value. The ordered-pair action
therefore preserves the singular cone in both directions.
-/

namespace GI.Height.OuterBudget.Quad

open GI.Orthogonal QuadraticMap

variable {F Z T : Type*} [Field F] [AddCommGroup Z] [Module F Z] [Group T]
    [Finite F] [Finite Z] {R : QuadraticForm F Z} (hr : Regular R)
    (q : Omega R →* T) (hk : q.ker ≤ Subgroup.center (Omega R))

include hk

theorem other_opp_affine (x : Z) : Opp (other hr q) (affine hr q x) ↔ R x ≠ 0 := by
  obtain ⟨c,hc,he⟩ := flip_left hr
  rw [other,axisRoot_opp_affine hr q hk,he,polar_smul_left,smul_eq_mul,mul_ne_zero_iff,
    and_iff_right hc,polar_comm,Recognize.right_pair]
  exact neg_ne_zero

theorem on_affine (a : pair hr q) (x : Z) :
    (affine hr q x).map a.val.toMonoidHom = affine hr q (coord hr q hk a x) := by
  rw [affine_eq,map_conj,((mem_pair hr q _).mp a.property).2,on_shift hr q hk,affine_eq]

theorem cone (a : pair hr q) (x : Z) : R (coord hr q hk a x) = 0 ↔ R x = 0 := by
  have h := opp_map_iff a.val (other hr q) (affine hr q x)
  rw [on_affine hr q hk,((mem_pair hr q _).mp a.property).2,
    other_opp_affine hr q hk,other_opp_affine hr q hk] at h
  exact not_iff_not.mp h

end GI.Height.OuterBudget.Quad
