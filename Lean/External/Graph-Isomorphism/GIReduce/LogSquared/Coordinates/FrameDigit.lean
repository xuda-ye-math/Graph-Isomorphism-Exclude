module

public import GIReduce.LogSquared.Coordinates.FrameReturn
public import GIReduce.LogSquared.Coordinates.FrameEntry

@[expose] public section

/-! # Recover one entry by fixing all the other tensor digits -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.FrameScale

open GI.Vector.Coordinates GI.Vector.Coordinates.Decompose Module PiTensorProduct
open scoped TensorProduct

variable {F I G : Type} [Field F] [Group G] [DecidableEq I]
    {V : I → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)]
    (M : TensorMotion F V G) (g : G)

variable [Fintype I] {w : I → ℕ} (B : ∀ i, Basis (Fin (w i)) F (V i))

theorem slot_digit (y : I) (A : End F (V y)) (v : ∀ i, Fin (w i)) (r s : Fin (w y)) :
    (Basis.piTensorProduct B).repr
      (slot F V y A (Basis.piTensorProduct B (Function.update v y s)))
        (Function.update v y r) = (B y).repr (A (B y s)) r := by
  rw [Basis.piTensorProduct_apply, slot_pure, Basis.piTensorProduct_repr_tprod_apply]
  rw [Finset.prod_eq_single y]
  · simp only [Function.update_self]
  · intro i _ h
    simp only [Function.update_of_ne h, Basis.repr_self, Finsupp.single_eq_same]
  · simp

theorem slot_unit (x : I) (j k : Fin (w x)) (v : ∀ i, Fin (w i)) :
    slot F V x (Units.matrix (B x) j k) (Basis.piTensorProduct B v) =
      if v x = k then Basis.piTensorProduct B (Function.update v x j) else 0 := by
  rw [Basis.piTensorProduct_apply,slot_pure,Units.on_basis]
  split
  · rw [Basis.piTensorProduct_apply]
    apply congrArg (PiTensorProduct.tprod F)
    funext i
    by_cases h : i = x
    · subst i
      simp
    simp [Function.update_of_ne h]
  exact (PiTensorProduct.tprod F).map_coord_zero x (Function.update_self ..)

end GI.LogSquared.Coordinates.FrameScale
end
