module

public import GITheory.Group.Height.Outer.PSL2.Quotient

@[expose] public section

/-!
# Removing square scalings by inner automorphisms

A diagonal element of SL₂ acts by a square and its reciprocal on
opposite coefficients. Two elements of the pair stabilizer that differ
by such a square on the upper root represent the same outer class.
-/

noncomputable section

namespace GI.Height.OuterBudget.RankTwo

open GI.LinearRoot
open scoped MatrixGroups

variable {F : Type*} [Field F]

theorem ij : (0 : Fin 2) ≠ 1 := by decide

def torus (c : Fˣ) : PSL(2,F) := proj (Fin 2) F (diag ij c)

theorem torus_upper (c : Fˣ) (x : F) :
    MulAut.conj (torus c) (upper x) = upper ((c : F)^2 * x) := by
  rw [MulAut.conj_apply,mul_inv_eq_iff_eq_mul,torus,upper,upper,← map_mul,← map_mul]
  exact congrArg _ (diag_action ij c x)

theorem torus_lower (c : Fˣ) (x : F) :
    MulAut.conj (torus c) (lower x) = lower ((↑(c⁻¹) : F)^2 * x) := by
  have he : diag ij c = diag ij.symm c⁻¹ := by rw [diag_swap ij c⁻¹,inv_inv]
  rw [MulAut.conj_apply,mul_inv_eq_iff_eq_mul,torus,he,lower,lower,← map_mul,← map_mul]
  exact congrArg _ (diag_action ij.symm c⁻¹ x)

variable [Finite F]

def scaling (c : Fˣ) : pair F :=
  ⟨MulAut.conj (torus c),fun x => ⟨_,torus_upper c x⟩,fun x => ⟨_,torus_lower c x⟩⟩

theorem scaling_first (c : Fˣ) (x : F) : first (scaling c) x = (c : F)^2 * x := by
  apply upper_injective
  rw [← on_upper]
  exact torus_upper c x

theorem project_scaling (c : Fˣ) : project F (scaling c) = 1 :=
  (QuotientGroup.eq_one_iff _).mpr ⟨torus c,rfl⟩

theorem same_class {e f : pair F} (c : Fˣ)
    (h : ∀ x, first e x = (c : F)^2 * first f x) : project F e = project F f := by
  have he : e = scaling c * f := by
    apply first_ext
    intro x
    rw [first_mul,scaling_first,h]
  rw [he,map_mul,project_scaling,one_mul]

theorem same_class_of_normalized {e f : pair F} (hn : normalized e = normalized f)
    (hc : IsSquare (first e 1 / first f 1)) : project F e = project F f := by
  obtain ⟨c,hc⟩ := hc.exists_sq
  have h : c ≠ 0 := by
    intro hz
    rw [hz,zero_pow (by decide)] at hc
    exact div_ne_zero (first_one_ne e) (first_one_ne f) hc
  apply same_class (Units.mk0 c h)
  intro x
  rw [first_normalized e x,first_normalized f x,hn,Units.val_mk0,
    (div_eq_iff (first_one_ne f)).mp hc]
  ring

end GI.Height.OuterBudget.RankTwo
