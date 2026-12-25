module

public import GIE.Scalars.Sylow
public import GIReduce.Bound.Ordinary.Elementary.Origin

@[expose] public section

/-! # A period bound for every scalar seen on a sourced module -/

noncomputable section
namespace GIE.Scalars

open GI GI.FiniteAlgebra Equiv
variable {K G V : Type} [Field K] [Group G] [AddCommGroup V] [Module K V]
variable {p b : ℕ} [Fact p.Prime]

open GI.Vector.Source
variable {D W : Type} [Group D] [AddCommGroup W] [Module (ZMod p) W]
    {ρ : LinearRight (ZMod p) D W}

theorem primary : IsPGroup p (Multiplicative W) := by
  intro x
  refine ⟨1,?_⟩
  rw [pow_one]
  apply Multiplicative.toAdd.injective
  rw [toAdd_pow,toAdd_one,← Nat.cast_smul_eq_nsmul (ZMod p),ZMod.natCast_self,zero_smul]

theorem period_on_origin [Finite G] (S : Origin G ρ) (π : G →* Perm (Fin b))
    (faithful : Function.Injective π) (g : D)
    (f : W → K) (add : ∀ x y, f (x+y) = f x + f y) (nz : ∃ v, f v ≠ 0)
    (c : K) (eqn : ∀ v, f (ρ.act g v) = c * f v) :
    ∃ j : ℕ, 0 < j ∧ j ≤ b*b ∧ c^j = 1 := by
  obtain ⟨s,hs,ht⟩ := S.lift g
  choose a ha ka using hs
  choose u hu _ using ht
  let t : MulAut S.A := {
    toFun := a
    invFun := u
    left_inv x := Subtype.ext (by rw [hu,ha,inv_inv,← mul_assoc s,mul_inv_cancel_left,mul_inv_cancel_right])
    right_inv x := Subtype.ext (by rw [ha,hu,inv_inv,← mul_assoc s⁻¹,inv_mul_cancel_left,inv_mul_cancel_right])
    map_mul' x y := Subtype.ext (by
      rw [ha,Subgroup.coe_mul,Subgroup.coe_mul,ha,ha]
      group)
  }
  let q : S.A →* Multiplicative W := MonoidHom.mk'
    (fun x => Multiplicative.ofAdd (S.project x)) (fun x y => congrArg _ (S.mul x y))
  refine scalar (π.comp S.A.subtype) (faithful.comp Subtype.val_injective) q ?_ (primary (p := p))
    t (π s) ?_ (fun x => f x.toAdd) c (fun x y => add _ _) ?_ ?_
  · intro x
    obtain ⟨v,hv⟩ := S.onto x.toAdd
    exact ⟨v,congrArg Multiplicative.ofAdd hv⟩
  · intro x
    change π (a x).val = _
    rw [ha,map_mul,map_mul,map_inv]
    rfl
  · intro x
    exact (congrArg f (ka x)).trans (eqn _)
  · obtain ⟨v,hv⟩ := nz
    exact ⟨Multiplicative.ofAdd v,hv⟩

end GIE.Scalars
