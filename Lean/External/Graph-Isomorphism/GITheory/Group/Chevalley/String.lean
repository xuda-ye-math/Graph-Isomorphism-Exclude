module

public import GITheory.Group.Chevalley.Root

@[expose] public section

/-!
# The matrices on the strings of a long simple root

Use coordinates `(((p,m),h),z,u,v)`. The first three coordinates
correspond to the two opposite roots and their Cartan coordinate.
The space Z collects the fixed coordinates. Its linear form records
the other Cartan entries contributing to the same root. The two
copies of W account for the length-two strings. The quadratic term
is written with integral coefficients so no division by two occurs.

For the signs and indexing of the infinitesimal operators see
`Mathlib.LinearAlgebra.RootSystem.GeckConstruction.Basic`. We work
directly with these group matrices in arbitrary characteristic.
-/

namespace GI.Chevalley

abbrev Space (F Z W : Type*) := ((F × F) × F) × Z × W × W

variable {F Z : Type*} [Field F] [AddCommGroup Z] [Module F Z]
  (ℓ : Z →ₗ[F] F) (W : Type*) [AddCommGroup W] [Module F W]

def step (a : F) (x : Space F Z W) : Space F Z W :=
  (((x.1.1.1 + a*(2*x.1.2 + ℓ x.2.1) + a^2*x.1.1.2,x.1.1.2),x.1.2 + a*x.1.1.2),
    x.2.1,x.2.2.1 + a • x.2.2.2,x.2.2.2)

theorem step_add (a b : F) (x : Space F Z W) :
    step ℓ W (a+b) x = step ℓ W a (step ℓ W b x) := by
  simp only [step]
  refine Prod.ext (Prod.ext (Prod.ext ?_ rfl) ?_) (Prod.ext rfl (Prod.ext ?_ rfl))
  · ring
  · ring
  · dsimp; rw [add_smul,add_comm (a • _),add_assoc]

theorem step_zero (x : Space F Z W) : step ℓ W 0 x = x := by simp [step]

def upper (a : F) : Space F Z W ≃ₗ[F] Space F Z W where
  toFun := step ℓ W a
  map_add' x y := by
    simp only [step,Prod.fst_add,Prod.snd_add,Prod.mk_add_mk,map_add]
    refine Prod.ext (Prod.ext (Prod.ext ?_ rfl) ?_) (Prod.ext rfl (Prod.ext ?_ rfl))
    · ring
    · ring
    · rw [smul_add,add_add_add_comm]
  map_smul' c x := by
    simp only [step,Prod.smul_fst,Prod.smul_snd,Prod.smul_mk,map_smul,RingHom.id_apply,smul_eq_mul]
    refine Prod.ext (Prod.ext (Prod.ext ?_ rfl) ?_) (Prod.ext rfl (Prod.ext ?_ rfl))
    · ring
    · ring
    · rw [smul_add,smul_comm]
  invFun := step ℓ W (-a)
  left_inv x := by rw [← step_add,neg_add_cancel,step_zero]
  right_inv x := by rw [← step_add,add_neg_cancel,step_zero]

theorem upper_apply (a : F) (x : Space F Z W) : upper ℓ W a x = step ℓ W a x := rfl

theorem upper_add (a b : F) : upper ℓ W (a+b) = upper ℓ W a * upper ℓ W b :=
  LinearEquiv.ext (step_add ℓ W a b)

theorem upper_zero : upper ℓ W 0 = 1 := LinearEquiv.ext (step_zero ℓ W)

def exchange (F Z : Type*) [Field F] [AddCommGroup Z] [Module F Z]
    (W : Type*) [AddCommGroup W] [Module F W] : Space F Z W ≃ₗ[F] Space F Z W :=
  ((LinearEquiv.prodComm F F F).prodCongr (LinearEquiv.refl F F)).prodCongr
    ((LinearEquiv.refl F Z).prodCongr (LinearEquiv.prodComm F W W))

def lower (a : F) : Space F Z W ≃ₗ[F] Space F Z W :=
  exchange F Z W * upper ℓ W a * exchange F Z W

theorem lower_apply (a : F) (x : Space F Z W) :
    lower ℓ W a x =
      (((x.1.1.1,x.1.1.2 + a*(2*x.1.2 + ℓ x.2.1) + a^2*x.1.1.1),x.1.2 + a*x.1.1.1),
        x.2.1,x.2.2.1,x.2.2.2 + a • x.2.2.1) := rfl

theorem opposed (a : F) (ha : a ≠ 0) : ¬ Commute (upper ℓ W a) (lower ℓ W 1) := by
  intro h
  have he := congrArg (fun g : Space F Z W ≃ₗ[F] Space F Z W =>
    (g (((1,0),0),0,0,0)).1.2) h.eq
  exact ha (by simpa [mul_apply_eq_comp,lower_apply,upper_apply,step] using he)

theorem upper_ne (a : F) (ha : a ≠ 0) : upper ℓ W a ≠ 1 := by
  intro he
  exact opposed ℓ W a ha (he.symm ▸ Commute.one_left _)

end GI.Chevalley
