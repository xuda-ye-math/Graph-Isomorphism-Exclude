module

public import GIReduce.Position.Batches.Mixed

@[expose] public section

/-!
# Linear transport on the space of evaluation maps

The right action is precomposition by the inverse operator action.
The independent right coefficient algebra is the opposite endomorphism
ring of the target, acting by postcomposition. These constructions do
not require finite dimensions or a choice of bases.
-/

noncomputable section

namespace GI.Position.Batches.Evaluation

open GI.FiniteAlgebra Module MulOpposite

variable {k H R U : Type*} [Field k] [Group H]
    [AddCommGroup R] [Module k R] [AddCommGroup U] [Module k U]

/-- The action used in the mixed transporter is genuinely linear. -/
def linear (σ : LinearRight k H R) : LinearRight k H (R →ₗ[k] U) where
  act h :=
    { toFun := fun z => z.comp (σ.act h⁻¹)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  act_one z := by
    apply LinearMap.ext
    intro b
    change z (σ.act (1 : H)⁻¹ b) = z b
    rw [inv_one,σ.act_one]
  act_mul g h z := by
    apply LinearMap.ext
    intro b
    change z (σ.act (g*h)⁻¹ b) = z (σ.act g⁻¹ (σ.act h⁻¹ b))
    rw [mul_inv_rev,σ.act_mul]

def action (σ : LinearRight k H R) : ProjectiveRight k H (R →ₗ[k] U) where
  act h := LinearEquiv.ofBijective ((linear σ).act h) ((linear σ).bijective h)
  act_mul g h := by
    refine ⟨1,fun z => ?_⟩
    rw [Units.val_one,one_smul]
    exact (linear σ).act_mul g h z

theorem apply_action (σ : LinearRight k H R) (h : H) (z : R →ₗ[k] U) (b : R) :
    (action σ).act h z b = z (σ.act h⁻¹ b) := rfl

def post : End k U →ₐ[k] End k (R →ₗ[k] U) where
  toFun a :=
    { toFun := fun z => a.comp z
      map_add' := by
        intro x y
        apply LinearMap.ext
        intro b
        exact map_add a (x b) (y b)
      map_smul' := by
        intro c x
        apply LinearMap.ext
        intro b
        exact map_smul a c (x b) }
  map_one' := rfl
  map_mul' := fun _ _ => rfl
  map_zero' := rfl
  map_add' := fun _ _ => rfl
  commutes' := fun _ => rfl

abbrev Coefficients (k U : Type*) [Field k] [AddCommGroup U] [Module k U] :=
  (End k U)ᵐᵒᵖ

def right : (Coefficients k U)ᵐᵒᵖ →ₐ[k] End k (R →ₗ[k] U) :=
  post.comp (AlgEquiv.opOp k (End k U)).symm.toAlgHom

scoped instance rightModule : Module (Coefficients k U)ᵐᵒᵖ (R →ₗ[k] U) :=
  Module.compHom _ (right (k := k) (U := U) (R := R)).toRingHom

scoped instance rightTower : IsScalarTower k (Coefficients k U)ᵐᵒᵖ (R →ₗ[k] U) :=
  ⟨fun _ _ _ => rfl⟩

theorem post_apply (a : Coefficients k U) (z : R →ₗ[k] U) (b : R) :
    (op a • z) b = a.unop (z b) := rfl

theorem commutes (σ : LinearRight k H R) (h : H) (z : R →ₗ[k] U)
    (a : Coefficients k U) :
    (action σ).act h (op a • z) = op a • (action σ).act h z := rfl

end GI.Position.Batches.Evaluation

