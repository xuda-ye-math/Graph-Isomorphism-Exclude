module

public import GITheory.Abelian.Types.Moves
public import GITheory.Abelian.Types.Product

@[expose] public section

/-!
# Transport of the principal kernel factors

Conjugation transports the coordinate kernels because the enlarged
action sends each component onto its indicated top translate.
-/

namespace GI.Abelian.Types.Projection

open GI.FiniteAlgebra GI.Vector.Affine Module GI.FiniteAlgebra.Solvable

variable {F G V : Type} {Q : Type*} [Field F] [Group G] [Group Q]
    [AddCommGroup V] [Module F V] {H : Subgroup G} [H.Normal]
    (p : Projection H Q) (ρ : LinearRight F G V)

variable [Finite V]

theorem coordinate_kernel (x : (p.top ρ).ker) (a : Index ρ H) :
    p.kernelProduct ρ x a = 1 ↔ ∀ v ∈ part a, (p.linear ρ).act x.val v = v := by
  rw [← restrict_kernel (p.ker_stable ρ a) x,MonoidHom.mem_ker]
  exact ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩

theorem moves : Preliminary.Moves (p.top ρ) (p.kernelProduct ρ) := by
  apply moves_of_kernel
  intro z a
  refine ⟨(p.labels ρ).act a (p.top ρ z),?_⟩
  intro x
  rw [p.coordinate_kernel,p.coordinate_kernel,MulAut.conjNormal_apply]
  constructor
  · intro h v hv
    rw [LinearRight.act_mul,LinearRight.act_mul,h _ (p.moved_to ρ z a hv),
      ← LinearRight.act_mul,mul_inv_cancel,LinearRight.act_one]
  · intro h v hv
    have ht := p.moved_to ρ z⁻¹ _ hv
    rw [map_inv,RightAction.act_inv] at ht
    have he := h _ ht
    rw [← LinearRight.act_mul,← mul_assoc,inv_mul_cancel_left,LinearRight.act_mul] at he
    exact ((p.linear ρ).bijective z⁻¹).1 he

end GI.Abelian.Types.Projection
