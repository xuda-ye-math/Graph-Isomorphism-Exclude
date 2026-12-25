module

public import GIReduce.Bound.Ordinary.TopPrincipal.Selection.Action.Kernel
public import GIReduce.Bound.Ordinary.TopPrincipal.Selection.Permutation.Normalizer
public import GIReduce.Bound.Ordinary.TopPrincipal.Decompose.Inner
public import GIReduce.Bound.Ordinary.TopPrincipal.Formal.Descent

@[expose] public section

/-!
# Local projective action of a slot stabilizer

Conjugation in the ambient matrix algebra determines each projective
map. In particular the kernel on the simple factor acts by scalars,
and an element of the selected lift acts by its slot matrix up to a
scalar. These two conclusions use the same local lifts.
-/

namespace GI.Vector.Affine.Frame.Selection.Presentation

open Module GI.FiniteAlgebra GI.Vector.Coordinates

variable {p d a R : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {K : N.NormalNode} {B : N.Packing K a R}
    {z : Selection B} {E : Type} [Field E] [Algebra N.powerBase.K E]
    (S : z.Presentation E) (i : z.family.I)

private def align {j : z.family.I} (h : j = i) (L : S.V j ≃ₗ[E] S.V i) :
    S.V i ≃ₗ[E] S.V i :=
  cast (congrArg (fun k => S.V k ≃ₗ[E] S.V i) h) L

private theorem align_apply {j : z.family.I} (h : j = i) (L : S.V j ≃ₗ[E] S.V i)
    (v : ∀ k, S.V k) :
    S.align i h L (v i) = L (v j) := by
  subst j
  rfl

private theorem align_matrix {j : z.family.I} (h : j = i) (L : S.V j ≃ₗ[E] S.V i)
    (g : N.G) (he : ∀ M, S.f i (LinearEquiv.conjAlgEquiv E L M) =
      (FourthPower.change E N.powerBase.representation).onEnd.act g (S.f j M))
    (M : End E (S.V i)) :
    S.f i (LinearEquiv.conjAlgEquiv E (S.align i h L) M) =
      (FourthPower.change E N.powerBase.representation).onEnd.act g (S.f i M) := by
  subst j
  exact he M

def fixedLift (g : z.slotStabilizer i) : S.V i ≃ₗ[E] S.V i :=
  cast (congrArg (fun k => S.V k ≃ₗ[E] S.V i) (z.slot_fixed i g)) (S.lift g.val i)

theorem fixedLift_apply (g : z.slotStabilizer i) (v : ∀ k, S.V k) :
    S.fixedLift i g (v i) = S.motion.move g.val v i :=
  S.align_apply i (z.slot_fixed i g) (S.lift g.val i) v

theorem fixedLift_matrix (g : z.slotStabilizer i) (M : End E (S.V i)) :
    S.f i (LinearEquiv.conjAlgEquiv E (S.fixedLift i g) M) =
      (FourthPower.change E N.powerBase.representation).onEnd.act g.val (S.f i M) :=
  S.align_matrix i (z.slot_fixed i g) (S.lift g.val i) g.val (S.realizes g.val i) M

def fixedAction : ProjectiveRight E (z.slotStabilizer i) (S.V i) where
  act := S.fixedLift i
  act_mul g h := by
    apply Decompose.scalar (S.fixedLift i (g*h)) ((S.fixedLift i g).trans (S.fixedLift i h))
    intro M
    apply S.hi i
    change _ = S.f i (LinearEquiv.conjAlgEquiv E (S.fixedLift i h)
      (LinearEquiv.conjAlgEquiv E (S.fixedLift i g) M))
    rw [S.fixedLift_matrix, S.fixedLift_matrix, S.fixedLift_matrix, Subgroup.coe_mul,
      LinearRight.act_mul]

theorem fixed_kernel :
    Normalized.ScalarKernel (S.fixedAction i) (z.localAut i) := by
  intro g hg
  apply Decompose.scalar (S.fixedLift i g) (LinearEquiv.refl E (S.V i))
  intro M
  apply S.hi i
  rw [S.fixedLift_matrix, S.fixes_matrix i g hg]
  rfl

theorem fixed_inner (A : S.Actions) (u : z.family.U i) :
    ∃ c : Eˣ, ∀ v,
      (S.fixedAction i).act (Subgroup.inclusion (z.le_slotStabilizer i) u) v =
      (c : E) • (A i).linear.act u v := by
  apply Decompose.scalar (S.fixedLift i (Subgroup.inclusion (z.le_slotStabilizer i) u))
    ((A i).linear.equiv u)
  intro M
  apply S.hi i
  rw [S.fixedLift_matrix]
  change _ = S.f i ((A i).linear.act u * M * (A i).linear.act u⁻¹)
  rw [map_mul, map_mul, (A i).exact, (A i).exact, Subgroup.coe_inv]
  rfl

end GI.Vector.Affine.Frame.Selection.Presentation
