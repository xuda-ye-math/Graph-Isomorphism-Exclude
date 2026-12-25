module

public import GITheory.LogSquared.Positions.ChiefKernel
public import GITheory.Group.Services.Factors

@[expose] public section

/-!
# Lifting the permutation of simple factors across a central extension
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.FiniteAlgebra Module

namespace Axis
open GI.Simple GI.RadicalFree Subgroup
variable {G Q I S : Type} [Group G] [Group Q] [Group S]
    {M : Subgroup Q} [M.Normal] (e : M ≃* (I → S))

def axis (i : I) : S →* Q :=
  (M.subtype.comp e.symm.toMonoidHom).comp
    ((factor S i).subtype.comp (factorEquiv S i).symm.toMonoidHom)

omit [M.Normal] in
theorem injective (i : I) : Function.Injective (axis e i) :=
  M.subtype_injective.comp (e.symm.injective.comp
    ((factor S i).subtype_injective.comp (factorEquiv S i).symm.injective))

omit [M.Normal] in
theorem range_iff (i : I) (x : M) : x.val ∈ (axis e i).range ↔ e x ∈ factor S i := by
  constructor
  · rintro ⟨y,hy⟩
    have h : e.symm ((factorEquiv S i).symm y).val = x := Subtype.ext hy
    rw [← h,e.apply_symm_apply]
    exact Subtype.property _
  intro hx
  let z : factor S i := ⟨e x,hx⟩
  refine ⟨factorEquiv S i z,?_⟩
  change (e.symm ((factorEquiv S i).symm (factorEquiv S i z)).val).val = x.val
  rw [MulEquiv.symm_apply_apply]
  exact congrArg Subtype.val (e.symm_apply_apply x)

variable [IsSimpleGroup S] [Group.IsPerfect S]

omit [M.Normal] in
theorem commute {i j : I} (hij : i ≠ j) (x y : S) :
    axis e i x * axis e j y = axis e j y * axis e i x := by
  let u := (factorEquiv S i).symm x
  let v := (factorEquiv S j).symm y
  have hc : u.val * v.val = v.val * u.val :=
    mem_centralizer_iff.mp ((factor_centralizer i v.val).mpr
      (mem_factor.mp v.property _ hij)) _ u.property
  let f := M.subtype.comp e.symm.toMonoidHom
  exact (map_mul f _ _).symm.trans ((congrArg f hc).trans (map_mul f _ _))

theorem conjugate (g : Q) (i : I) {x : Q} (hx : x ∈ (axis e i).range) :
    g*x*g⁻¹ ∈ (axis e (indexPerm e g i)).range := by
  have hm : x ∈ M := by obtain ⟨a,rfl⟩ := hx; exact Subtype.property _
  let a : M := ⟨x,hm⟩
  have ha := (range_iff e i a).mp hx
  have hb := (moves_factorPerm (conjugation e g) i (e a)).mp ha
  rw [conjugation_apply,e.symm_apply_apply] at hb
  exact (range_iff e _ (MulAut.conjNormal g a)).mpr hb

end Axis

end GI.LogSquared.Positions
end

