module

public import GITheory.Group.Height.Outer.PSL2.Normalize.Column

@[expose] public section

/-!
# Simultaneous normalization of opposite root groups

Each automorphism becomes a preserver of both specified root groups
after one inner adjustment. The incompatible column case would make
the two opposite unit transvections commute in the projective group.
-/

namespace GI.Height.OuterBudget.RankTwo

open Matrix Matrix.SpecialLinearGroup GI.LinearRoot
open scoped MatrixGroups

variable {F : Type*} [Field F]

namespace Normalize

theorem opposite [Finite F] : ¬ Commute (lower (1 : F)) (upper (1 : F)) := by
  intro h
  have hc := commute_lift (SpecialLinearGroup.transvection (show (1 : Fin 2) ≠ 0 by decide)
    (1 : F)) (show (0 : Fin 2) ≠ 1 by decide) 1 h
  have he := congrArg (fun z : Matrix (Fin 2) (Fin 2) F => z 1 1)
    (commute_single _ _ hc)
  simp [transvection_coe,Matrix.mul_apply,Fin.sum_univ_two] at he

theorem upper_commute (x y : F) : Commute (upper x) (upper y) := by
  show upper x * upper y = upper y * upper x
  rw [← upper_add,← upper_add,add_comm]

theorem second [Finite F] (e : MulAut PSL(2,F))
    (hu : ∀ x : F, ∃ y : F, e (upper x) = upper y) :
    ∃ a : F, Preserves (MulAut.conj (upper a) * e) := by
  obtain ⟨s,hs⟩ := one_side e (show (1 : Fin 2) ≠ 0 by decide)
  change ∀ x : F, ∃ y : F, (MulAut.conj s * e) (lower x) = lower y at hs
  have hl (x : F) : ∃ y : F, e (lower x) = MulAut.conj s⁻¹ (lower y) := by
    obtain ⟨y,hy⟩ := hs x
    refine ⟨y,?_⟩
    rw [← hy,map_inv]
    exact (MulEquiv.symm_apply_apply _ _).symm
  rcases column s⁻¹ with h|⟨a,h⟩
  · obtain ⟨x,hx⟩ := hl 1
    obtain ⟨y,hy⟩ := h x
    obtain ⟨z,hz⟩ := hu 1
    exfalso
    apply opposite (F := F)
    show lower (1 : F) * upper 1 = upper 1 * lower 1
    apply e.injective
    rw [map_mul,map_mul,hx,hy,hz]
    exact (upper_commute _ _).eq
  refine ⟨a,?_,?_⟩
  · intro x
    obtain ⟨y,hy⟩ := hu x
    refine ⟨y,?_⟩
    change MulAut.conj _ (e _) = _
    rw [hy,MulAut.conj_apply,(upper_commute a y).eq,mul_inv_cancel_right]
  intro x
  obtain ⟨y,hy⟩ := hl x
  obtain ⟨z,hz⟩ := h y
  refine ⟨z,?_⟩
  rw [map_mul] at hz
  change MulAut.conj _ (e _) = _
  rw [hy]
  exact hz

end Normalize

theorem normalize [Finite F] (e : MulAut PSL(2,F)) :
    ∃ g : PSL(2,F), Preserves (MulAut.conj g * e) := by
  obtain ⟨t,ht⟩ := Normalize.one_side e (show (0 : Fin 2) ≠ 1 by decide)
  obtain ⟨a,ha⟩ := Normalize.second (MulAut.conj t * e) ht
  exact ⟨upper a * t,by rwa [map_mul,mul_assoc]⟩

end GI.Height.OuterBudget.RankTwo
