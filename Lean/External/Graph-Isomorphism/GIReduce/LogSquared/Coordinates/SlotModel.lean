module

public import GIReduce.LogSquared.Coordinates.AtlasNode
public import GIReduce.Bound.Ordinary.TopPrincipal.Formal.Extension

@[expose] public section

/-!
# From local comparisons to one normalized projective action
-/

namespace GI.LogSquared.Coordinates

noncomputable section
open GI.FiniteAlgebra GI.Position.Batches.Mixed GI.Vector.Coordinates
open scoped TensorProduct

namespace SlotModel
variable {G X ι I F : Type} [Field F] [Group G] [Fintype X] [DecidableEq X] [DecidableEq ι]
    {Y : Layout G X ι} {W : I → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module F (W i)]
    [Fintype I] (S : Slots F Y W)

def action : LineModel Y F (⨂[F] x, W x) where
  model := S.extension.projective
  one := S.extension.operator_one
  disjoint _ _ h _ hg hl _ hk ht := S.disjoint h hg hl hk ht

theorem factor {H : Type} [Group H] (M : TensorMotion F W H) (lines : I → Prop)
    [DecidablePred lines] (e : ∀ x, lines x → W x ≃ₗ[F] F)
    (hl : ∀ x, lines x → ¬S.small x) (g : H) (t : Y.ambient)
    (h : S.Matches lines t (M.π g) (M.lift g))
    (f : (⨂[F] x, W x) →ₗ[F] (⨂[F] x, W x))
    (hf : ∃ a : Fˣ, ∀ v, f v = (a : F) • M.operator g v) :
    ∃ c : Fˣ, ∀ v, (action S).model.act t v = (c : F) • f v := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := S.factor lines e hl t _ _ h
  refine ⟨(a*b)⁻¹,fun v => ?_⟩
  have hv : M.operator g v = (b : F) • S.extension.operator t v := hb v
  rw [ha,hv,← mul_smul (a : F),← Units.val_mul,← mul_smul,← Units.val_mul,
    inv_mul_cancel,Units.val_one,one_smul]
  rfl

end SlotModel
end

end GI.LogSquared.Coordinates

