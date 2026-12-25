module

public import GIReduce.Bound.Ordinary.TopPrincipal.Alternating.Letters

@[expose] public section

/-!
# Compatibility of the letter bijections

Uniqueness of the natural relabeling gives the unit and product
laws. In a fixed slot the right action uses the inverse of the
local permutation of the full slot stabilizer.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Selection

open Equiv

variable {p d a R : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {K : N.NormalNode} {B : N.Packing K a R}
    (z : Selection B)

theorem letterMove_one (i : z.family.I) (hi : z.isAlternating i) (h : z.π 1 i = i) :
    z.letterMove 1 i i h hi hi = Equiv.refl _ := by
  apply GI.Alternating.relabel_unique ((by decide : 4 ≤ 7).trans (z.letterSeven i hi))
  rw [z.letterMove_equiv,letterQuotient,z.factorEquivAt_one]
  apply MulEquiv.ext
  intro t
  change (z.letterModel i hi) ((z.letterModel i hi).symm t) = _
  rw [MulEquiv.apply_symm_apply]
  apply Subtype.ext
  rfl

theorem letterMove_mul (g h : N.G) (i j k : z.family.I)
    (hj : z.π h i = j) (hk : z.π g j = k) (he : z.π (g*h) i = k)
    (hi : z.isAlternating i) (h₁ : z.isAlternating j) (h₂ : z.isAlternating k) :
    z.letterMove (g*h) i k he hi h₂ =
      (z.letterMove g j k hk h₁ h₂).trans (z.letterMove h i j hj hi h₁) := by
  apply GI.Alternating.relabel_unique ((by decide : 4 ≤ 7).trans (z.letterSeven i hi))
  apply MulEquiv.ext
  intro t
  have ht : ((z.letterMove g j k hk h₁ h₂).trans (z.letterMove h i j hj hi h₁)).altCongrHom t =
      (z.letterMove h i j hj hi h₁).altCongrHom ((z.letterMove g j k hk h₁ h₂).altCongrHom t) :=
    Subtype.ext rfl
  apply (z.letterModel i hi).symm.injective
  apply (z.factorEquivAt (g*h) i k he).injective
  rw [ht,← z.letterMove_apply,z.factorEquivAt_mul g h i j k hj hk he,
    MulEquiv.trans_apply,← z.letterMove_apply,← z.letterMove_apply]

theorem letterMove_stabilizer (i : z.family.I) (hi : z.isAlternating i)
    (g : z.slotStabilizer i) :
    z.letterMove g.val i i (z.slot_fixed i g) hi hi =
      (z.localPerm i (z.letterModel i hi) (z.letterSeven i hi) g)⁻¹ := by
  apply GI.Alternating.relabel_unique ((by decide : 4 ≤ 7).trans (z.letterSeven i hi))
  rw [z.letterMove_equiv,letterQuotient,z.factorEquivAt_stabilizer,
    ← GI.Alternating.conjugation_eq,map_inv,z.localPerm_conj]
  rfl

end GI.Vector.Affine.Frame.Selection
