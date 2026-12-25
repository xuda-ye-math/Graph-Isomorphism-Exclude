module

public import GITheory.LogSquared.Polar.Gram

@[expose] public section

/-!
# The split symplectic tag needs no nonsingular tail
-/

set_option autoImplicit false
namespace GI.LogSquared.Polar
open Matrix Module GI.Simple.ClassicalBridge GI.ClassicalGroup
open _root_.CFSG.Open
variable {F I : Type} [Field F] [Fintype I] [DecidableEq I] {l m : ℕ}

open Models
abbrev EmptyPart (F : Type) := Fin 0 → F

def halves (F : Type) [Field F] (l : ℕ) :
    Whole F (EmptyPart F) l ≃ₗ[F] (Pair l → F) where
  toFun x := Sum.elim x.1 x.2.1
  invFun y := (y ∘ Sum.inl,y ∘ Sum.inr,0)
  left_inv x := Prod.ext rfl (Prod.ext rfl (Subsingleton.elim _ _))
  right_inv y := by funext i; cases i <;> rfl
  map_add' x y := by funext i; cases i <;> rfl
  map_smul' c x := by funext i; cases i <;> rfl

theorem halves_value (x y : Whole F (EmptyPart F) l) :
    halves F l x ⬝ᵥ (gram l F *ᵥ halves F l y) = alternating x y := by
  rw [Models.gram,fromBlocks_mulVec,zero_mulVec,zero_mulVec,neg_mulVec,one_mulVec,one_mulVec,
    zero_add,add_zero,dotProduct,Fintype.sum_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr,Pi.neg_apply,Function.comp_apply,mul_neg,
    Finset.sum_neg_distrib]
  rw [alternating,sub_eq_add_neg]
  rfl

theorem symplectic_model : Model (StatedSp l F) := by
  refine ⟨gram_pair,?_⟩
  let e := halves F l
  have hd : Nat.card (Pair l) = 2*l := by rw [Nat.card_sum,Nat.card_fin,two_mul]
  apply realize e hd.ge (by omega) (RingEquiv.refl F) 1 (fun _ => rfl)
  apply symplectic_inside.enlarge
  intro g hg
  change convertMatrix e g ∈ StatedSp l F
  apply Subgroup.subset_closure
  apply (gram_test (gram l F) (convertMatrix e g).val).mpr
  intro x y
  obtain ⟨a,rfl⟩ := e.surjective x
  obtain ⟨b,rfl⟩ := e.surjective y
  rw [convert_apply,convert_apply]
  exact (halves_value _ _).trans ((hg a b).trans (halves_value a b).symm)

end GI.LogSquared.Polar
