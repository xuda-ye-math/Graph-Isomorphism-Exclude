module

public import GITheory.Group.Height.Outer.Orthogonal.Cover.Split.Triple
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic

@[expose] public section

/-!
# Left and right elementary operations in the derived group

Conjugation by a diagonal matrix rescales the elementary parameter.
A commutator therefore realizes left multiplication by a unit
transvection. Transposition gives the corresponding right operation.
-/

namespace GI.Height.OuterBudget.Quad.Split

open GI.Orthogonal Matrix
open scoped commutatorElement

variable {F : Type*} [Field F]

def change (d : (M F)ˣ) : M F ≃ₗ[F] M F :=
  (Units.mulLeftLinearEquiv F (M F) d).trans (Units.mulRightLinearEquiv F d⁻¹)

theorem change_apply (d : (M F)ˣ) (x : M F) : change d x = d.val * x * d⁻¹.val := rfl

theorem change_mem (d : (M F)ˣ) : change d ∈ isometries F := by
  apply (mem_group _ _).mpr
  intro x
  change (change d x).det = x.det
  rw [change_apply,det_mul,det_mul,mul_right_comm,← det_mul,d.mul_inv,det_one,one_mul]

theorem left_commutator (d : (M F)ˣ) (u w : M F) (hu : u.det = 1)
    (hw : d.val * u = w * u * d.val) :
    ∃ g : derived F, ∀ x, g.val x = w * x := by
  let l := Units.mulLeftLinearEquiv F (M F) (asUnit u hu)
  have hl : l ∈ isometries F := by
    apply (mem_group _ _).mpr
    intro x
    change (u*x).det = x.det
    rw [det_mul,hu,one_mul]
  let g : derived F := ⟨⁅change d,l⁆,
    Subgroup.commutator_mem_commutator (change_mem d) hl⟩
  have hc (x : M F) : g.val ((l * change d) x) = (change d * l) x := by
    change ⁅change d,l⁆ ((l * change d) x) = _
    rw [← mul_apply_eq_comp,commutatorElement_def,mul_assoc (change d*l) (change d)⁻¹ l⁻¹,
      ← _root_.mul_inv_rev,inv_mul_cancel_right]
  refine ⟨g,fun x => ?_⟩
  obtain ⟨x,rfl⟩ := (l * change d).surjective x
  rw [hc,mul_apply_eq_comp,mul_apply_eq_comp,change_apply,change_apply]
  change d.val * (u*x) * d⁻¹.val = w * (u * (d.val * x * d⁻¹.val))
  rw [← Matrix.mul_assoc d.val,hw]
  simp only [Matrix.mul_assoc]

def up (a : F) : M F := !![1,a;0,1]

def down (a : F) : M F := !![1,0;a,1]

theorem left_pair [Finite F] (hf : 3 ≤ Nat.card F) :
    (∃ g : derived F, ∀ x, g.val x = up 1 * x) ∧
    (∃ g : derived F, ∀ x, g.val x = down 1 * x) := by
  have hc : 1 < Nat.card Fˣ := by rw [Nat.card_units]; omega
  have : Nontrivial Fˣ := Finite.one_lt_card_iff_nontrivial.mp hc
  obtain ⟨c,hc'⟩ := exists_ne (1 : Fˣ)
  have hc₁ : c.val ≠ 1 := fun h => hc' (Units.ext h)
  let b := (c.val - 1)⁻¹
  have he : c.val * b = b + 1 := by
    have h : (c.val-1) * b = 1 := mul_inv_cancel₀ (sub_ne_zero.mpr hc₁)
    rw [sub_one_mul,sub_eq_iff_eq_add,add_comm] at h
    exact h
  constructor
  · let d := GeneralLinearGroup.mkOfDetNeZero !![c.val,0;0,1] (by simp [det_fin_two])
    apply left_commutator d (up b) _ (by simp [up,det_fin_two])
    change !![c.val,0;0,1] * up b = up 1 * up b * !![c.val,0;0,1]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [up,he,add_comm]
  let d := GeneralLinearGroup.mkOfDetNeZero !![1,0;0,c.val] (by simp [det_fin_two])
  apply left_commutator d (down b) _ (by simp [down,det_fin_two])
  change !![1,0;0,c.val] * down b = down 1 * down b * !![1,0;0,c.val]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [down,he,add_comm]

theorem right_action {a : M F} {g : derived F} (hg : ∀ x, g.val x = a * x) :
    ∃ k : derived F, ∀ x, k.val x = x * aᵀ := by
  let t := transposeLinearEquiv (Fin 2) (Fin 2) F F
  have ht : t ∈ isometries F := (mem_group _ _).mpr (fun x => det_transpose x)
  have hn : t ∈ Subgroup.normalizer (derived F) :=
    Subgroup.normalizer_commutator_ge_left (isometries F) (isometries F) ht
  refine ⟨⟨_,(Subgroup.mem_normalizer_iff.mp hn _).mp g.property⟩,fun x => ?_⟩
  change (g.val xᵀ)ᵀ = _
  rw [hg,transpose_mul,transpose_transpose]

end GI.Height.OuterBudget.Quad.Split
