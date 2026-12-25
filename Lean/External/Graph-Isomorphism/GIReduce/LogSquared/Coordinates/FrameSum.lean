module

public import GIReduce.LogSquared.Coordinates.FrameDigit

@[expose] public section

/-! # One sum over tensor columns suffices to conjugate a local matrix unit -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.FrameScale

open GI.Vector.Coordinates GI.Vector.Coordinates.Decompose Module PiTensorProduct
open scoped TensorProduct

variable {F I G : Type} [Field F] [Group G] [DecidableEq I]
    {V : I → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)]
    (M : TensorMotion F V G) (g : G)

variable [Fintype I] {w : I → ℕ} (B : ∀ i, Basis (Fin (w i)) F (V i))
variable (T : (⨂[F] i, V i) ≃ₗ[F] (⨂[F] i, V i))
    (x y : I) (j k : Fin (w x)) (r s : Fin (w y)) (v : ∀ i, Fin (w i))

def summand (t : ∀ i, Fin (w i)) : F :=
  let b := Basis.piTensorProduct B
  if t x = k then
    b.repr (T (b (Function.update v y s))) t *
      b.repr (T.symm (b (Function.update t x j))) (Function.update v y r)
  else 0

theorem sum_columns {m : ℕ} (e : (∀ i, Fin (w i)) ≃ Fin m) :
    (∑ u, summand B T x y j k r s v (e.symm u)) =
      (Basis.piTensorProduct B).repr
        (T.symm.conj (slot F V x (Units.matrix (B x) j k))
          (Basis.piTensorProduct B (Function.update v y s))) (Function.update v y r) := by
  let b := Basis.piTensorProduct B
  let U := slot F V x (Units.matrix (B x) j k)
  let z := T (b (Function.update v y s))
  rw [Equiv.sum_comp e.symm (summand B T x y j k r s v)]
  change _ = b.coord (Function.update v y r) (T.symm (U z))
  conv => rhs; rw [← b.sum_repr z, map_sum, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro t _
  simp only [U,b,map_smul,slot_unit, Basis.coord_apply,smul_eq_mul,summand,z]
  split <;> simp

end GI.LogSquared.Coordinates.FrameScale
end
