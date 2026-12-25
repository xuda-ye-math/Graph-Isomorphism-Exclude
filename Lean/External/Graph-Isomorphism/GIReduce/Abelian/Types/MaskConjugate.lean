module

public import GIReduce.Abelian.Preliminary.Direct.Read
public import GITheory.Abelian.Types.PrincipalMoves

@[expose] public section

/-!
# Covariance of a single chart coordinate

Conjugating a masked element is the same as transporting its row
and masking the conjugate there. The proof uses only the indexed
coordinate kernels, so no chosen quotient representatives enter.
-/

namespace GI.Abelian.Types

open GI.Abelian.Preliminary

variable {G Q I : Type*} [Group G] [Group Q] {K : I → Type} [∀ i, Group (K i)]
    (π : G →* Q) (e : π.ker ≃* (∀ i, K i))

variable [DecidableEq I]

theorem mask_conjugate (g : G) (u : Equiv.Perm I)
    (h : ∀ i (x : π.ker), e (MulAut.conjNormal g x) i = 1 ↔ e x (u.symm i) = 1)
    (x : π.ker) (i : I) :
    Direct.mask π e Direct.singleton (u i) (MulAut.conjNormal g x) =
      MulAut.conjNormal g (Direct.mask π e Direct.singleton i x) := by
  apply e.injective
  funext j
  rw [Direct.mask_apply]
  by_cases he : j = u i
  · subst j
    rw [ite_eq_left (by simp [Direct.singleton])]
    have hz := (h (u i) (x * (Direct.mask π e Direct.singleton i x)⁻¹)).mpr (by
      rw [u.symm_apply_apply,map_mul,map_inv,Pi.mul_apply,Pi.inv_apply,Direct.mask_apply,
        ite_eq_left (by simp [Direct.singleton]),mul_inv_cancel])
    rw [map_mul,map_inv,map_mul,map_inv,Pi.mul_apply,Pi.inv_apply] at hz
    exact mul_inv_eq_one.mp hz
  rw [ite_eq_right (by simp [Direct.singleton,he])]
  symm
  apply (h _ _).mpr
  have hne : u.symm j ≠ i := fun h₁ => he (u.symm_apply_eq.mp h₁)
  rw [Direct.mask_apply,ite_eq_right (by simp [Direct.singleton,hne])]

namespace Projection

open GI.FiniteAlgebra GI.Vector.Affine Module GI.FiniteAlgebra.Solvable

variable {F A V : Type} [Field F] [Group A] [AddCommGroup V] [Module F V]
    {H : Subgroup A} [H.Normal] (p : Projection H Q) (ρ : LinearRight F A V)
    [Finite V]

theorem conjugate_entry (z : p.enlarged ρ) (a : Index ρ H) (x : (p.top ρ).ker) :
    p.kernelProduct ρ (MulAut.conjNormal z x) a = 1 ↔
      p.kernelProduct ρ x (((p.labels ρ).toPerm (p.top ρ z)).symm a) = 1 := by
  change _ ↔ p.kernelProduct ρ x (((p.labels ρ).toPerm (p.top ρ z))⁻¹ a) = 1
  rw [RightAction.inv_toPerm_apply,p.coordinate_kernel,p.coordinate_kernel,MulAut.conjNormal_apply]
  constructor
  · intro h v hv
    have ht := p.moved_to ρ z⁻¹ _ hv
    rw [map_inv,RightAction.act_inv] at ht
    have he := h _ ht
    rw [← LinearRight.act_mul,← mul_assoc,inv_mul_cancel_left,LinearRight.act_mul] at he
    exact ((p.linear ρ).bijective z⁻¹).1 he
  · intro h v hv
    rw [LinearRight.act_mul,LinearRight.act_mul,h _ (p.moved_to ρ z a hv),
      ← LinearRight.act_mul,mul_inv_cancel,LinearRight.act_one]

end Projection

end GI.Abelian.Types
