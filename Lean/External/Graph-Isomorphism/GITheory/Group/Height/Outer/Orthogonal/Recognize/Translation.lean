module

public import GITheory.Group.Height.Outer.Orthogonal.Shear
public import GITheory.Group.Height.Outer.Orthogonal.Recognize.Kernel

@[expose] public section

/-!
# Detecting axis translations by their action on the flag

A transformation fixing the first vector and acting trivially on
the quotient of its perpendicular has a unique translation parameter.
It is read off from the last component of the opposite vector's image.
-/

namespace GI.Height.OuterBudget.Quad.Recognize

open GI.Orthogonal QuadraticMap

variable {F Z : Type*} [Field F] [AddCommGroup Z] [Module F Z] {R : QuadraticForm F Z}

theorem polar_preserve (g : Omega R) (v w : Model F Z) :
    polar (modelQ R) (g.val v) (g.val w) = polar (modelQ R) v w := by
  simp only [polar,modelQ_apply,← map_add,preserve]

theorem left_pair (R : QuadraticForm F Z) (v : Model F Z) :
    polar (modelQ R) (left F Z) v = v.1.2 := by simp [modelQ_polar,left]

theorem right_pair (R : QuadraticForm F Z) (v : Model F Z) :
    polar (modelQ R) v (right F Z) = v.1.1 := by simp [modelQ_polar,right]

theorem second {g : Omega R} (he : g.val (left F Z) = left F Z) (v : Model F Z) :
    (g.val v).1.2 = v.1.2 := by
  have h := polar_preserve g (left F Z) v
  rwa [he,left_pair,left_pair] at h

theorem opposite {g : Omega R} (he : g.val (left F Z) = left F Z) :
    g.val (right F Z) = point R (g.val (right F Z)).2 := by
  have h := preserve g (right F Z)
  have h2 : (g.val (right F Z)).1.2 = 1 := second he _
  rw [form,h2,mul_one,form] at h
  exact Prod.ext (Prod.ext (eq_neg_of_add_eq_zero_left (by simpa [right] using h)) h2) rfl

theorem as_shear {g : Omega R} (he : g.val (left F Z) = left F Z)
    (hm : ∀ x : Model F Z, x.1.2 = 0 → (g.val x).2 = x.2) :
    g.val = shear R (g.val (right F Z)).2 1 := by
  apply LinearEquiv.ext
  intro x
  let u := (g.val (right F Z)).2
  have hh := hm (x - x.1.2 • right F Z) (by simp [right])
  have hu : (g.val x).2 = x.2 + x.1.2 • u := by
    rw [map_sub,map_smul] at hh
    apply sub_eq_iff_eq_add.mp
    simpa only [Prod.snd_sub,Prod.smul_snd,show (right F Z).2 = 0 by rfl,smul_zero,
      sub_zero] using hh
  have hp := polar_preserve g x (right F Z)
  rw [opposite he,right_pair,modelQ_polar,second he x,hu] at hp
  change (g.val x).1.1 * 1 + x.1.2 * -R u + polar R (x.2 + x.1.2 • u) u = _ at hp
  rw [polar_add_left,polar_smul_left,polar_self,two_smul,smul_eq_mul] at hp
  rw [shear_apply]
  simp only [move,one_pow,mul_one,one_mul]
  refine Prod.ext (Prod.ext ?_ (second he _)) hu
  change (g.val x).1.1 = x.1.1 - polar R x.2 u - x.1.2 * R u
  rw [← hp]
  ring

end GI.Height.OuterBudget.Quad.Recognize
