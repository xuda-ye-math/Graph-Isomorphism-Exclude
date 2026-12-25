module

public import GITheory.Group.Height.Outer.PSU.RankAction.Action
public import GITheory.Group.Height.Outer.PSU.RankAction.Pair
public import GITheory.Group.Unitary.RankOne

@[expose] public section

/-!
# A rank-one subgroup on the hyperbolic plane

Rescale the second component of the fixed-field action by a nonzero
skew scalar. The lower transvections become central translations.
The upper transvections are their conjugates by the unitary exchange.
These two formulas place the whole action in the special unitary group.
-/

noncomputable section

namespace GI.Height.OuterBudget.Unitary.RankAction

open Matrix GI.Hermitian
open scoped MatrixGroups

variable (ι : Type*) {F : Type*} [Field F] [StarRing F] [Fintype ι]
    (δ : F) (hd : δ ≠ 0) (hs : star δ = -δ)

def frame : ((F × F) × (ι → F)) ≃ₗ[F] V ι F where
  toFun v := (v.1.1,v.2,δ*v.1.2)
  invFun v := ((v.1,δ⁻¹*v.2.2),v.2.1)
  left_inv v := by simp [hd]
  right_inv v := by simp [hd]
  map_add' v w := by simp [mul_add]
  map_smul' c v := by simp [mul_left_comm]

def linear : SL(2,fixed F) →* (V ι F ≃ₗ[F] V ι F) :=
  let w := frame ι δ hd
  MonoidHom.mk' (fun g => w.symm.trans ((action (ι → F) g).trans w)) (by
    intro g h
    apply LinearEquiv.ext
    intro v
    simp only [map_mul,LinearEquiv.trans_apply,mul_apply_eq_comp,w.symm_apply_apply])

omit [Fintype ι] in
private theorem linear_apply (g : SL(2,fixed F)) (v : V ι F) :
    linear ι δ hd g v =
      ((g.val 0 0 : F)*v.1 + (g.val 0 1 : F)*(δ⁻¹*v.2.2),v.2.1,
        δ*((g.val 1 0 : F)*v.1 + (g.val 1 1 : F)*(δ⁻¹*v.2.2))) := rfl

include hs in
theorem admissible (x : fixed F) : Admissible (0 : ι → F) (δ*x) := by
  rw [Admissible,star_mul,hs,fixed_star,zero_B,neg_zero]
  ring

private theorem linear_lower (x : fixed F) :
    linear ι δ hd (lower x) = (shift 0 (δ*x) (admissible ι δ hs x)).val := by
  apply LinearEquiv.ext
  intro v
  rw [linear_apply,shift_apply]
  simp [lower,SpecialLinearGroup.transvection_coe]
  field_simp
  ring

private theorem linear_upper (x : fixed F) :
    linear ι δ hd (upper x) =
      (MulAut.conj (weyl ι δ hd hs) (shift 0 (δ*(-x : fixed F)) (admissible ι δ hs (-x)))).val := by
  rw [MulAut.conj_apply,Subgroup.coe_mul,Subgroup.coe_inv,eq_mul_inv_iff_mul_eq]
  apply LinearEquiv.ext
  intro v
  rw [mul_apply_eq_comp,linear_apply,weyl_apply,Subgroup.coe_mul,mul_apply_eq_comp,
    shift_apply,weyl_apply]
  simp [upper,SpecialLinearGroup.transvection_coe]
  constructor <;> field_simp
  simp

def plane : SL(2,fixed F) →* SU ι F :=
  (linear ι δ hd).codRestrict (SU ι F) (by
    apply root_induction (fun g => linear ι δ hd g ∈ SU ι F)
    · intro x
      rw [linear_upper ι δ hd hs]
      exact Subtype.property _
    · intro x
      rw [linear_lower ι δ hd hs]
      exact Subtype.property _
    intro g h hg hh
    rw [map_mul]
    exact (SU ι F).mul_mem hg hh)

theorem plane_apply (g : SL(2,fixed F)) (v : V ι F) :
    (plane ι δ hd hs g).val v =
      ((g.val 0 0 : F)*v.1 + (g.val 0 1 : F)*(δ⁻¹*v.2.2),v.2.1,
        δ*((g.val 1 0 : F)*v.1 + (g.val 1 1 : F)*(δ⁻¹*v.2.2))) := rfl

theorem plane_injective : Function.Injective (plane ι δ hd hs) := by
  intro g h he
  apply action_injective (Z := ι → F)
  apply LinearEquiv.ext
  intro v
  let w := frame ι δ hd
  have he' := congrArg (fun a : SU ι F => a.val (w v)) he
  change w (action (ι → F) g (w.symm (w v))) = w (action (ι → F) h (w.symm (w v))) at he'
  rw [w.symm_apply_apply] at he'
  exact w.injective he'

theorem plane_lower (x : fixed F) :
    plane ι δ hd hs (lower x) = shift 0 (δ*x) (admissible ι δ hs x) :=
  Subtype.ext (linear_lower ι δ hd hs x)

theorem plane_upper (x : fixed F) :
    plane ι δ hd hs (upper x) =
      MulAut.conj (weyl ι δ hd hs) (plane ι δ hd hs (lower (-x))) := by
  rw [plane_lower]
  exact Subtype.ext (linear_upper ι δ hd hs x)

end GI.Height.OuterBudget.Unitary.RankAction
