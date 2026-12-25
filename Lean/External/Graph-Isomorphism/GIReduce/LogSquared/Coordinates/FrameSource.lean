module

public import GIReduce.LogSquared.Coordinates.FrameRefit
public import GIReduce.Bound.Ordinary.TopPrincipal.Formal.Stationary

@[expose] public section

/-! # Read a moving source without reindexing its column -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.FrameScale

open GI.Vector.Coordinates GI.Position.Batches.Mixed Module

variable {F G X ι I : Type} [Field F] [Group G] [Fintype X] [DecidableEq X] [DecidableEq ι]
    {Y : Layout G X ι} {W : I → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module F (W i)]
    (D : Slots F Y W) (g : Y.ambient) (x : Subtype D.small)

theorem source_small : D.small (D.extension.π g x.val) := by
  have e : D.extension.π g x.val = (D.rows.symm (Y.smallPermutation g (D.rows x))).val :=
    Equiv.Perm.ofSubtype_apply_of_mem (D.moving.π g) x.property
  rw [e]
  exact Subtype.property _

abbrev sourceSlot : Subtype D.small := ⟨_,source_small D g x⟩

theorem source_row : Y.smallPermutation g (D.rows x) = D.rows (sourceSlot D g x) := by
  have e : D.rows.symm (Y.smallPermutation g (D.rows x)) = sourceSlot D g x :=
    Subtype.ext (Equiv.Perm.ofSubtype_apply_of_mem (D.moving.π g) x.property).symm
  rw [← e,D.rows.apply_symm_apply]

def localStep :
    Y.Small D.U (D.rows (sourceSlot D g x)) ≃ₗ[F] Y.Small D.U (D.rows x) :=
  ((Y.smallMotion D.localAction).identify g (D.rows x) _ (source_row D g x)).symm

theorem step_apply (v : ∀ i, W i) :
    D.frame x (D.extension.move g v x.val) =
      localStep D g x (D.frame (sourceSlot D g x) (v (D.extension.π g x.val))) := by
  rw [D.extension_small, localStep, LinearEquiv.eq_symm_apply]
  refine ((Y.smallMotion D.localAction).identify_apply g (D.rows x) _ (source_row D g x) (D.read v)).trans ?_
  exact TensorMotion.sectionAt_e D.rows D.frame (fun y => v y.val) (sourceSlot D g x)

theorem lift_apply (v : W (D.extension.π g x.val)) :
    D.extension.lift g x.val v =
      (D.frame x).symm (localStep D g x (D.frame (sourceSlot D g x) v)) := by
  classical
  let z := Function.update (fun i => (0 : W i)) (D.extension.π g x.val) v
  have hz : z (D.extension.π g x.val) = v := Function.update_self ..
  rw [← hz, LinearEquiv.eq_symm_apply]
  exact step_apply D g x z

end GI.LogSquared.Coordinates.FrameScale
end
