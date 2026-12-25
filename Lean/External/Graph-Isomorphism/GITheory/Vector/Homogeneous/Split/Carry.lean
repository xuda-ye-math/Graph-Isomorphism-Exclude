module

public import GITheory.Vector.Homogeneous.Split.Core
public import GITheory.Abelian.Types.Moves

@[expose] public section

/-!
# Conjugation on block stabilizers

Moving a block on the right by an element of the ambient group
transports its stabilizer by conjugation by the inverse element.
The local kernel is transported because the block itself is carried
bijectively to its image. The resulting isomorphism on child kernels
also carries the projection of each element of the common core.
-/

noncomputable section
namespace GI.Vector.Homogeneous.Split

open GI.FiniteAlgebra GI.Abelian Module

variable {F G V I : Type} [Field F] [Group G] [AddCommGroup V] [Module F V]
    {ρ : LinearRight F G V} {K : Subgroup G}

namespace System

variable (S : System ρ K I) [K.Normal] {Q : Type} [Group Q] (p : Types.Projection K Q)
  {i j : I} {g : G} (h : S.τ.act i g = j)

include h in
theorem carry_mem (k : S.Ki i) : MulAut.conjNormal g⁻¹ k.val ∈ S.Ki j := by
  have hk : S.τ.act i k.val.val = i := k.property
  change S.τ.act j (g⁻¹*k.val.val*(g⁻¹)⁻¹) = j
  rw [inv_inv,← h,← RightAction.act_mul,← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul,
    RightAction.act_mul,hk]

def carry (h : S.τ.act i g = j) : S.Ki i →* S.Ki j :=
  ((MulAut.conjNormal g⁻¹).toMonoidHom.comp (S.Ki i).subtype).codRestrict _ (S.carry_mem h)

theorem carry_val (k : S.Ki i) :
    (S.carry h k).val.val = g⁻¹*k.val.val*g := by
  change g⁻¹*k.val.val*(g⁻¹)⁻¹ = _
  rw [inv_inv]

theorem carry_onto : Function.Surjective (S.carry h) := by
  intro x
  have hh := (S.τ.act_eq_iff i j g).mp h
  refine ⟨S.carry hh x,Subtype.ext (Subtype.ext ?_)⟩
  rw [S.carry_val,S.carry_val,inv_inv,← mul_assoc,← mul_assoc,inv_mul_cancel,one_mul,
    inv_mul_cancel_right]

theorem carry_fix (k : S.Ki i) :
    S.kernelMap p i k = 1 ↔ S.kernelMap p j (S.carry h k) = 1 := by
  have he (x : V) : ρ.act (S.carry h k).val.val (ρ.act g x) = ρ.act g (ρ.act k.val.val x) := by
    rw [S.carry_val,← ρ.act_mul,← ρ.act_mul,← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul]
  rw [S.kernel_fix,S.kernel_fix]
  constructor
  · intro hk y hy
    rw [← h,← S.map_eq] at hy
    obtain ⟨x,hx,rfl⟩ := hy
    rw [he,hk _ hx]
  intro hk x hx
  have hm := S.moved i g hx
  rw [h] at hm
  exact (ρ.vectors.actEquiv g).injective ((he x).symm.trans (hk _ hm))

include h in
theorem transport :
    ∃ e : S.J p i ≃* S.J p j, ∀ x : S.core,
      S.project p j (MulAut.conjNormal g⁻¹ x) = e (S.project p i x) := by
  obtain ⟨e,he⟩ := Types.descend_iso (S.kernelMap p i) ((S.kernelMap p j).comp (S.carry h))
    (S.kernelMap_onto p i) ((S.kernelMap_onto p j).comp (S.carry_onto h))
    (SetLike.ext (fun k => S.carry_fix p h k))
  exact ⟨e,fun x => he (S.coreToKi i x)⟩

include h in
theorem transport_back :
    ∃ e : S.J p j ≃* S.J p i, ∀ x : S.core,
      S.project p i (MulAut.conjNormal g x) = e (S.project p j x) := by
  obtain ⟨e,he⟩ := S.transport p ((S.τ.act_eq_iff _ _ _).mp h)
  rw [inv_inv] at he
  exact ⟨e,he⟩

end System
end GI.Vector.Homogeneous.Split
