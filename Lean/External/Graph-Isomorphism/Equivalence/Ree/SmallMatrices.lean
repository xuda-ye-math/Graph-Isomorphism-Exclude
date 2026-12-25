module

public import Equivalence.Ree.SmallWeyl
public import GITheory.Group.Ree.Action.Coordinates.Generate
public import GITheory.Group.Classification.Bridge.Classical.Orthogonal

@[expose] public section

/-!
# The seven-dimensional realization

After ordering the short weights from highest to lowest, a diagonal sign
change gives the local matrix convention. The Weyl representative becomes
minus the reversal matrix. We identify the two torus parameters separately.
-/

noncomputable section

namespace GI.Equivalence.Ree

open _root_.CFSG.Blueprint.Chevalley _root_.CFSG.LieType.Chevalley
open _root_.CFSG.LieType.Ree _root_.CFSG.LieType.Ree.ReeTag
open GI.Simple.ClassicalBridge Matrix

namespace Small

variable {K : Type} [Field K]

def signs (v : Fin 7 → K) : Fin 7 → K :=
  ![v 0, -v 1, -v 2, v 3, v 4, -v 5, -v 6]

theorem signs_twice (v : Fin 7 → K) : signs (signs v) = v := by
  funext j
  fin_cases j <;> simp [signs]

def signMap (K : Type) [Field K] : (Fin 7 → K) ≃ₗ[K] (Fin 7 → K) where
  toFun := signs
  invFun := signs
  left_inv := signs_twice
  right_inv := signs_twice
  map_add' u v := by funext j; fin_cases j <;> simp [signs, add_comm]
  map_smul' a v := by funext j; fin_cases j <;> simp [signs]

variable [CharP K 3]

def matrix (K : Type) [Field K] [CharP K 3] :
    adjointGroup .G2 K →* (GI.Ree.Mat K)ˣ :=
  columns.symm.toMonoidHom.comp ((signMap K).autCongr.toMonoidHom.comp (rep K))

theorem matrix_injective [Finite K] : Function.Injective (matrix K) :=
  columns.symm.injective.comp ((signMap K).autCongr.injective.comp faithful)

theorem matrix_ext {g : adjointGroup .G2 K} {b : (GI.Ree.Mat K)ˣ}
    (h : ∀ v, signs (rep K g (signs v)) = b.val *ᵥ v) : matrix K g = b := by
  apply columns.injective
  apply LinearEquiv.ext
  intro v
  simp only [matrix, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply,
    LinearEquiv.autCongr_apply_apply, columns_apply]
  exact h v

theorem image_weyl (π : K ≃+* K) :
    matrix K (orbitLift .G2 K (0 : Fin 1)) = (GI.Ree.weyl π).val := by
  have he : orbitLift .G2 K (0 : Fin 1) =
      weylElement .G2 K (0 : Fin 2) * (weylElement .G2 K (1 : Fin 2) *
      (weylElement .G2 K (0 : Fin 2) * (weylElement .G2 K (1 : Fin 2) *
      (weylElement .G2 K (0 : Fin 2) * weylElement .G2 K (1 : Fin 2))))) := by
    change ([weylElement .G2 K (0 : Fin 2), weylElement .G2 K (1 : Fin 2),
      weylElement .G2 K (0 : Fin 2), weylElement .G2 K (1 : Fin 2),
      weylElement .G2 K (0 : Fin 2), weylElement .G2 K (1 : Fin 2)]).prod = _
    simp only [List.prod_cons, List.prod_nil, mul_one]
  rw [he]
  apply matrix_ext
  intro v
  change _ = (-Fin.revPerm.permMatrix K) *ᵥ v
  simp only [map_mul, mul_apply_eq_comp, weyl0, weyl1, neg_mulVec, permMatrix_mulVec]
  funext j
  fin_cases j <;> simp [signs, w0, w1, Fin.rev]

attribute [local simp] three_zero four_one two_neg_one

theorem diagonal_zero (u : Kˣ) (v : Fin 7 → K) :
    rep K (torusElement .G2 K (0 : Fin 2) u) v =
      ![v 0, u.val * v 1, u.val⁻¹ * v 2, v 3, u.val * v 4, u.val⁻¹ * v 5, v 6] := by
  erw [torus_word, liftW]
  simp only [map_mul, mul_apply_eq_comp, weyl0_inv, positive0, negative0]
  funext j
  fin_cases j <;> simp [pos0, w0inv, reflect] <;> field_simp <;> ring

theorem diagonal_one (u : Kˣ) (v : Fin 7 → K) :
    rep K (torusElement .G2 K (1 : Fin 2) u) v =
      ![u.val * v 0, u.val⁻¹ * v 1, u.val ^ 2 * v 2, v 3, (u.val⁻¹)^2 * v 4,
        u.val * v 5, u.val⁻¹ * v 6] := by
  erw [torus_word, liftW]
  simp only [map_mul, mul_apply_eq_comp, weyl1_inv, positive1, negative1]
  funext j
  fin_cases j <;> simp [pos1, w1inv, reflect] <;> field_simp <;> ring_nf <;> simp

def diagonalWord (a : ℕ) (u : Kˣ) : adjointGroup .G2 K :=
  torusElement .G2 K (0 : Fin 2) u * torusElement .G2 K (1 : Fin 2) (u ^ (3 ^ a : ℕ))

omit [CharP K 3] in
theorem diagonal_val (a : ℕ) (u : Kˣ) :
    (diagonalWord a u).val = smallReeTorusElt a K u := rfl

theorem image_diagonal [Finite K] (a : ℕ) (u : Kˣ) :
    matrix K (diagonalWord a u) = (GI.Ree.diagonal (iterateFrobeniusEquiv K 3 a) u).val := by
  apply matrix_ext
  intro v
  change _ = GI.Ree.D (iterateFrobeniusEquiv K 3 a) u *ᵥ v
  simp only [diagonalWord, map_mul, mul_apply_eq_comp, diagonal_zero, diagonal_one]
  funext j
  rw [GI.Ree.D, mulVec_diagonal]
  fin_cases j <;> simp [signs, GI.Ree.weights, iterateFrobenius_def, div_eq_mul_inv] <;> ring

end Small

end GI.Equivalence.Ree
