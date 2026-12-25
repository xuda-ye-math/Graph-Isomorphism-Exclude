module

public import GIReduce.LogSquared.Coordinates.FrameScale
public import GIReduce.Bound.Ordinary.TopPrincipal.Formal.Extension

@[expose] public section

/-! # Substituting independently scaled frames in a mixed layout -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.FrameScale

open GI.Vector.Coordinates GI.Position.Batches.Mixed PiTensorProduct
open scoped TensorProduct

variable {F G X ι I : Type} [Field F] [Group G] [Fintype X] [DecidableEq X] [DecidableEq ι]
    {Y : Layout G X ι} {W : I → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module F (W i)]
    (D : Slots F Y W)
    (E : ∀ x : Subtype D.small, W x.val ≃ₗ[F] Y.Small D.U (D.rows x))
    (a : I → Fˣ) (ha : ∀ x v, E x v = (a x.val : F) • D.frame x v)

def refit : Slots F Y W := { D with frame := E }

include ha in
theorem read_refit (v : ∀ j, W j) (x : Y.LocalRow) :
    (refit D E).read v x = (a (D.rows.symm x).val : F) • D.read v x := by
  obtain ⟨y,rfl⟩ := D.rows.surjective x
  change TensorMotion.sectionAt D.rows E (fun i => v i.val) (D.rows y) =
    _ • TensorMotion.sectionAt D.rows D.frame (fun i => v i.val) (D.rows y)
  rw [D.rows.symm_apply_apply, TensorMotion.sectionAt_e, TensorMotion.sectionAt_e, ha]

include ha in
theorem move_refit (g : Y.ambient) (v : ∀ j, W j) (x : I) :
    (refit D E).extension.move g v x =
      (ratio D.extension a g x : F) • D.extension.move g v x := by
  by_cases hx : D.small x
  · let b : Subtype D.small := ⟨x,hx⟩
    have he : D.extension.π g x = (D.rows.symm (Y.smallPermutation g (D.rows b))).val :=
      Equiv.Perm.ofSubtype_apply_of_mem (D.moving.π g) hx
    apply (E b).injective
    have hf := (refit D E).extension_small g v b
    change E b ((refit D E).extension.move g v x) =
      (Y.smallMotion D.localAction).lift g (D.rows b)
        ((refit D E).read v (Y.smallPermutation g (D.rows b))) at hf
    erw [hf,read_refit D E a ha, map_smul,map_smul,ha,D.extension_small g v b]
    rw [ratio,he,← mul_smul,← Units.val_mul,div_mul_cancel]
    rfl
  rw [idle D.extension a g x (D.fixed_index g x hx), Units.val_one,one_smul,
      D.extension_pinned g v x hx,(refit D E).extension_pinned g v x hx]
  rfl

include ha in
theorem operator_refit [Fintype I] (g : Y.ambient) (z : ⨂[F] x, W x) :
    (refit D E).extension.operator g z = D.extension.operator g z := by
  refine Eq.trans ?_ (exact_operator D.extension a g z)
  induction z using PiTensorProduct.induction_on with
  | smul_tprod r v =>
    rw [map_smul,map_smul,TensorMotion.pure,TensorMotion.pure]
    exact congrArg (fun w => r • PiTensorProduct.tprod F w) (funext (move_refit D E a ha g v))
  | add x y hx hy => rw [map_add,map_add,hx,hy]

end GI.LogSquared.Coordinates.FrameScale
end
