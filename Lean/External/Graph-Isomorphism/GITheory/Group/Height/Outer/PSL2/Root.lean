module

public import GITheory.Group.LinearRoot.RankTwo
public import GITheory.Group.LinearRoot.Preserve

@[expose] public section

/-!
# Opposite root groups in the projective special linear group

Both parameterizations by the additive field are faithful in the
central quotient. Fixing these two parameterized groups suffices to
determine a group automorphism.
-/

namespace GI.Height.OuterBudget.RankTwo

open Matrix
open scoped MatrixGroups

variable {F : Type*} [Field F]

def upper (x : F) : PSL(2,F) :=
  LinearRoot.proj (Fin 2) F (SpecialLinearGroup.transvection (show (0 : Fin 2) ≠ 1 by decide) x)

def lower (x : F) : PSL(2,F) :=
  LinearRoot.proj (Fin 2) F (SpecialLinearGroup.transvection (show (1 : Fin 2) ≠ 0 by decide) x)

def Preserves (e : MulAut PSL(2,F)) : Prop :=
  (∀ x : F, ∃ y : F, e (upper x) = upper y) ∧
  (∀ x : F, ∃ y : F, e (lower x) = lower y)

theorem upper_add (x y : F) : upper (x+y) = upper x * upper y := by
  rw [upper,LinearRoot.add,map_mul]
  rfl

theorem lower_add (x y : F) : lower (x+y) = lower x * lower y := by
  rw [lower,LinearRoot.add,map_mul]
  rfl

@[simp] theorem upper_zero : upper (0 : F) = 1 := by
  rw [upper,SpecialLinearGroup.transvection_coeff_zero,map_one]

@[simp] theorem lower_zero : lower (0 : F) = 1 := by
  rw [lower,SpecialLinearGroup.transvection_coeff_zero,map_one]

theorem upper_injective : Function.Injective (upper (F := F)) := by
  intro x y he
  have h : upper (-y+x) = 1 := by rw [upper_add,he,← upper_add,neg_add_cancel,upper_zero]
  exact (neg_add_eq_zero.mp (LinearRoot.survives _ _ ((QuotientGroup.eq_one_iff _).mp h))).symm

theorem lower_injective : Function.Injective (lower (F := F)) := by
  intro x y he
  have h : lower (-y+x) = 1 := by rw [lower_add,he,← lower_add,neg_add_cancel,lower_zero]
  exact (neg_add_eq_zero.mp (LinearRoot.survives _ _ ((QuotientGroup.eq_one_iff _).mp h))).symm

theorem ext {f g : MulAut PSL(2,F)} (hu : ∀ x, f (upper x) = g (upper x))
    (hl : ∀ x, f (lower x) = g (lower x)) : f = g := by
  apply MulEquiv.ext
  intro z
  obtain ⟨m,rfl⟩ := LinearRoot.proj_surj z
  let p := LinearRoot.proj (Fin 2) F
  apply SL2.transvection_induction (fun a => f (p a) = g (p a)) _ _ m
  · intro i j hij x
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact hu x
    · exact hl x
    · exact (hij rfl).elim
  intro a b ha hb
  rw [map_mul,map_mul,map_mul,ha,hb]

end GI.Height.OuterBudget.RankTwo
