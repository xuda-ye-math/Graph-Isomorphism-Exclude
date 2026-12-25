module

public import GIReduce.Bound.Ordinary.Elementary.Coordinates.Transition
public import GIReduce.Bound.Ordinary.Elementary.Coordinates.FourPositions

@[expose] public section

/-!
# Four independent local quotient choices

The fourfold output is an indexed tensor of the single-copy outputs.
Both the action of a slot motion and its scalar restriction on the
complementary alternating group can be checked one choice at a time.
-/

noncomputable section

namespace GI.Vector.Coordinates.Pieces

open GI.Vector.Affine.Frame PiTensorProduct Module
open scoped TensorProduct

variable {F U V : Type} [Field F] [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]
    (A : Pieces F U) (B : Pieces F V)

abbrev copies (_ : Fin 4) := A

abbrev four : Pieces F (FourthPower.Space F U) where
  I := Fin 4 → A.I
  W := Output A.copies
  q a := (project A.copies a).comp (fourPositions F U).toLinearMap
  onto a := (onto_product A.copies a).comp (fourPositions F U).surjective
  joint := fun _ _ h => (fourPositions F U).injective (joint_product A.copies h)

theorem four_apply (a : Fin 4 → A.I) (v : FourthPower.Space F U) :
    A.four.q a v = project A.copies a (fourPositions F U v) := rfl

theorem four_power (a : Fin 4 → A.I) (x : U) :
    A.four.q a (FourthPower.tensor F x) = tprod F (fun j => A.q (a j) x) := by
  rw [A.four_apply,fourPositions_power,project_pure]

theorem four_card : Fintype.card A.four.I = Fintype.card A.I ^ 4 := by
  change Fintype.card (Fin 4 → A.I) = _
  rw [Fintype.card_fun,Fintype.card_fin]

theorem four_size (r : ℕ) (hr : Fintype.card A.I ≤ finrank F U ^ r) :
    Fintype.card A.four.I ≤ finrank F (FourthPower.Space F U) ^ r := by
  rw [A.four_card,FourthPower.dimension,← pow_mul,mul_comm,pow_mul]
  exact Nat.pow_le_pow_left hr _

variable (e : U ≃ₗ[F] V) (a : Fin 4 → A.I) (b : Fin 4 → B.I)
    (he : ∀ j x, A.q (a j) x = 0 → B.q (b j) (e x) = 0)

def induced : A.four.W a →ₗ[F] B.four.W b :=
  PiTensorProduct.map (fun i => A.transition B e (a i) (b i))

include he in
theorem induced_project (v : ⨂[F] _ : Fin 4, U) :
    A.induced B e a b (project A.copies a v) =
      project B.copies b (PiTensorProduct.congr (fun _ : Fin 4 => e) v) := by
  induction v using PiTensorProduct.induction_on with
  | smul_tprod c v =>
    rw [map_smul,map_smul,map_smul,map_smul,induced,project_pure,
      PiTensorProduct.map_tprod,congr_tprod,project_pure]
    exact congrArg (fun f => c • tprod F f) (funext fun j => A.transition_eq B e (he j) (v j))
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]

include he in
theorem induced_eq (v : FourthPower.Space F U) :
    A.induced B e a b (A.four.q a v) = B.four.q b (fourth F e v) := by
  rw [A.four_apply,B.four_apply,fourPositions_move,A.induced_project B e a b he]

include he in
theorem four_carry (v : FourthPower.Space F U) (hv : A.four.q a v = 0) :
    B.four.q b (fourth F e v) = 0 := by
  rw [← A.induced_eq B e a b he,hv,map_zero]

include he in
theorem four_transition (w : A.four.W a) :
    A.four.transition B.four (fourth F e) a b w = A.induced B e a b w := by
  obtain ⟨v,rfl⟩ := A.four.onto a w
  rw [A.four.transition_eq B.four _ (A.four_carry B e a b he),A.induced_eq B e a b he]

end GI.Vector.Coordinates.Pieces
