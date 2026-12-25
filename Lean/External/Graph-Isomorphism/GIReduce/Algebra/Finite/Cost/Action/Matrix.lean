module

public import GIReduce.Algebra.Finite.Subspace.Coordinates
public import GIReduce.Algebra.Finite.Cost.Action.Graph
public import GITheory.Algebra.Finite.LinearAction
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section

/-!
# Matrices for sifted right actions

The stored unit has the inverse matrix as its value and the
forward matrix as its inverse. Thus the unit-valued map is a
homomorphism for the given right action.
-/

namespace GI.FiniteAlgebra.ActionProgram

open Module PermutationProgram

variable {F G V X : Type*} [Field F] [Group G] [AddCommGroup V] [Module F V]
    {n : ℕ} (b : Basis (Fin n) F V) (ρ : LinearRight F G V)

def matrix (g : G) : Matrix (Fin n) (Fin n) F := Matrix.of fun i j => Coordinates.probe b i (ρ.act g (Coordinates.row b j))

theorem matrix_eq (g : G) : matrix b ρ g = LinearMap.toMatrix b b (ρ.act g) := by
  ext i j
  unfold matrix
  rw [LinearMap.toMatrix_apply,Coordinates.row_eq]
  rfl

theorem matrix_one : matrix b ρ 1 = 1 := by
  rw [matrix_eq,show ρ.act 1 = LinearMap.id from LinearMap.ext ρ.act_one,LinearMap.toMatrix_id]

theorem matrix_mul (g h : G) : matrix b ρ (g*h) = matrix b ρ h * matrix b ρ g := by
  rw [matrix_eq,matrix_eq,matrix_eq,
    show ρ.act (g*h) = (ρ.act h).comp (ρ.act g) from LinearMap.ext (ρ.act_mul g h),
    LinearMap.toMatrix_comp b b b]

def image : G →* (Matrix (Fin n) (Fin n) F)ˣ where
  toFun g := ⟨matrix b ρ g⁻¹,matrix b ρ g,
    by rw [← matrix_mul,mul_inv_cancel,matrix_one],
    by rw [← matrix_mul,inv_mul_cancel,matrix_one]⟩
  map_one' := Units.ext (show matrix b ρ (1:G)⁻¹ = 1 by rw [inv_one,matrix_one])
  map_mul' g h := Units.ext (show matrix b ρ (g*h)⁻¹ = _ by rw [mul_inv_rev,matrix_mul]; rfl)

variable [Fintype X] [DecidableEq X] (π : RightAction G X) (xs : List X)
    (hf : Function.Injective π.toPerm) (hx : ∀ x, x ∈ xs) (s : List G)

def forward (pairs : List (G × (Matrix (Fin n) (Fin n) F)ˣ)) (g : G) : Matrix (Fin n) (Fin n) F :=
  ↑(value π xs pairs g)⁻¹

include hf hx in
theorem forward_eq (g : G) (hg : g ∈ listGroup s) :
    forward π xs (graph s (image b ρ)) g = matrix b ρ g := by
  rw [forward,value_eq π xs hf hx s _ g hg]
  rfl

include hf hx in
theorem linear (g : G) (hg : g ∈ listGroup s) (v : V) :
    (forward π xs (graph s (image b ρ)) g).mulVec (b.repr v) = b.repr (ρ.act g v) := by
  rw [forward_eq b ρ π xs hf hx s g hg,matrix_eq,LinearMap.toMatrix_mulVec_repr]

variable [DecidableEq F] [DecidableEq G]

include hf hx in
theorem image_spec {k a : ℕ} (hk : xs.length ≤ k) (ha : s.length ≤ a)
    (g : G) (hg : g ∈ listGroup s) :
    Computes (sourceAction π (Matrix (Fin n) (Fin n) F)ˣ) (evaluate xs (graph s (image b ρ)) g)
      (image b ρ g) (recoverUnits (Fintype.card X) k a) :=
  evaluate_spec π xs hf hx s _ hk ha g hg

end GI.FiniteAlgebra.ActionProgram
