module

public import GITheory.Auxiliary.SingleExponential.Components.Synchronization.Arrows.Centers
public import GITheory.Algebra.Finite.InnerMatrix
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Reindex

@[expose] public section

/-!
# Semilinear lifts of ring isomorphisms between matrix algebras

A matrix algebra acts on row vectors from the right, which identifies it
with the row endomorphisms of the coordinate space. A ring isomorphism
between two matrix algebras over fields carries scalar matrices to scalar
matrices and therefore induces an isomorphism of the coefficient fields.
After untwisting by this field isomorphism the map fixes scalars, hence is
inner, and the implementing unit gives a semilinear bijection of the
coordinate spaces which realizes the ring isomorphism by transport.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Synchronization.Bridge

open GI.Auxiliary.SingleExponential.Components.Synchronization
open GI.FiniteAlgebra GI.Position.Batches Matrix MulOpposite

section Row

variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n]

/-- A square matrix as a row endomorphism of the coordinate space. -/
def rowRing : Matrix n n K ≃+* RowEnd K (n → K) where
  toFun A := op A.toLinearMapRight'
  invFun f := LinearMap.toMatrixRight' f.unop
  left_inv A := Matrix.toLinearMapRight'.symm_apply_apply A
  right_inv f := unop_injective (Matrix.toLinearMapRight'.apply_symm_apply f.unop)
  map_mul' A B := unop_injective (Matrix.toLinearMapRight'_mul A B)
  map_add' A B := unop_injective (map_add Matrix.toLinearMapRight' A B)

theorem rowRing_apply (A : Matrix n n K) (v : n → K) : (rowRing A).unop v = v ᵥ* A := rfl

theorem rowRing_scalar (c : K) (v : n → K) : (rowRing (scalar n c)).unop v = c • v := by
  rw [rowRing_apply]
  ext j
  simp [Matrix.vecMul_diagonal, mul_comm]

end Row

section Scalars

variable {K L m n : Type*} [Field K] [Field L] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n]

theorem exists_scalar (ψ : Matrix n n L ≃+* Matrix m m K) (c : L) :
    ∃ d : K, ψ (scalar n c) = scalar m d := by
  have h : ψ (scalar n c) ∈ Set.range (scalar m) := by
    refine mem_range_scalar_iff_commute_single'.mpr fun i j => ?_
    have hc : Commute (ψ.symm (single i j 1)) (scalar n c) :=
      (scalar_commute c (fun r => Commute.all c r) _).symm
    have hm := hc.map ψ
    rwa [ψ.apply_symm_apply] at hm
  obtain ⟨d, hd⟩ := h
  exact ⟨d, hd.symm⟩

variable [Nonempty m] [Nonempty n]

/-- The value of the induced map of coefficient fields. -/
def scalarFun (ψ : Matrix n n L ≃+* Matrix m m K) (c : L) : K :=
  Classical.choose (exists_scalar ψ c)

omit [Nonempty m] [Nonempty n] in
theorem scalarFun_spec (ψ : Matrix n n L ≃+* Matrix m m K) (c : L) :
    ψ (scalar n c) = scalar m (scalarFun ψ c) :=
  Classical.choose_spec (exists_scalar ψ c)

omit [Nonempty n] in
theorem scalarFun_eq (ψ : Matrix n n L ≃+* Matrix m m K) {c : L} {d : K}
    (h : ψ (scalar n c) = scalar m d) : scalarFun ψ c = d :=
  scalar_inj.mp ((scalarFun_spec ψ c).symm.trans h)

/-- A ring isomorphism of matrix algebras over fields induces an isomorphism of the fields. -/
def scalarEquiv (ψ : Matrix n n L ≃+* Matrix m m K) : L ≃+* K where
  toFun := scalarFun ψ
  invFun := scalarFun ψ.symm
  left_inv c := scalarFun_eq ψ.symm (by rw [← scalarFun_spec, ψ.symm_apply_apply])
  right_inv d := scalarFun_eq ψ (by
    rw [← scalarFun_spec ψ.symm d]
    exact ψ.apply_symm_apply _)
  map_mul' a b := scalarFun_eq ψ (by
    rw [map_mul (scalar n), map_mul ψ, scalarFun_spec, scalarFun_spec, ← map_mul (scalar m)])
  map_add' a b := scalarFun_eq ψ (by
    rw [map_add (scalar n), map_add ψ, scalarFun_spec, scalarFun_spec, ← map_add (scalar m)])

theorem scalarEquiv_spec (ψ : Matrix n n L ≃+* Matrix m m K) (c : L) :
    ψ (scalar n c) = scalar m (scalarEquiv ψ c) := scalarFun_spec ψ c

theorem scalarEquiv_eq (ψ : Matrix n n L ≃+* Matrix m m K) {c : L} {d : K}
    (h : ψ (scalar n c) = scalar m d) : scalarEquiv ψ c = d := scalarFun_eq ψ h

end Scalars

section Lift

variable {K L m n : Type*} [Field K] [Field L] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n]

/-- Apply a field isomorphism to every coordinate and rename the coordinates. -/
def twistVec (γ : K ≃+* L) (r : m ≃ n) (v : m → K) : n → L := fun j => γ (v (r.symm j))

/-- Apply a field isomorphism to every entry and rename rows and columns. -/
def twistMat (γ : K ≃+* L) (r : m ≃ n) : Matrix m m K ≃+* Matrix n n L :=
  γ.mapMatrix.trans (reindexAlgEquiv L L r).toRingEquiv

theorem twistMat_apply (γ : K ≃+* L) (r : m ≃ n) (A : Matrix m m K) (i j : n) :
    twistMat γ r A i j = γ (A (r.symm i) (r.symm j)) := rfl

theorem twistVec_vecMul (γ : K ≃+* L) (r : m ≃ n) (v : m → K) (A : Matrix m m K) :
    twistVec γ r (v ᵥ* A) = twistVec γ r v ᵥ* twistMat γ r A := by
  ext j
  simp only [twistVec, vecMul, dotProduct, map_sum, map_mul, twistMat_apply]
  exact (Equiv.sum_comp r.symm fun i => γ (v i) * γ (A i (r.symm j))).symm

theorem twistMat_scalar (γ : K ≃+* L) (r : m ≃ n) (c : K) :
    twistMat γ r (scalar m c) = scalar n (γ c) := by
  ext i j
  rw [twistMat_apply, scalar_apply, scalar_apply, diagonal_apply, diagonal_apply]
  by_cases h : i = j
  · subst h
    simp
  · have h' : r.symm i ≠ r.symm j := fun e => h (r.symm.injective e)
    simp [h, h']

/-- A ring isomorphism of matrix algebras which acts on scalars through `γ⁻¹` is the
transport along a `γ`-semilinear bijection of the coordinate spaces. -/
theorem semilinear_inner [Nonempty n] (γ : K ≃+* L) (r : m ≃ n)
    (ψ : Matrix n n L ≃+* Matrix m m K)
    (hψ : ∀ c, ψ (scalar n c) = scalar m (γ.symm c)) :
    ∃ ℓ : SemilinearEquiv γ (m → K) (n → L), ∀ A v, ℓ (v ᵥ* ψ A) = ℓ v ᵥ* A := by
  let e : Matrix n n L ≃+* Matrix n n L := ψ.trans (twistMat γ r)
  have he : ∀ c : L, e (scalar n c) = scalar n c := fun c => by
    change twistMat γ r (ψ (scalar n c)) = _
    rw [hψ, twistMat_scalar, γ.apply_symm_apply]
  obtain ⟨u, hu⟩ := InnerMatrix.inner e he
  have huu : (u : Matrix n n L) * (↑u⁻¹ : Matrix n n L) = 1 := Units.mul_inv u
  have huu' : (↑u⁻¹ : Matrix n n L) * (u : Matrix n n L) = 1 := Units.inv_mul u
  refine ⟨{
    toAddEquiv := {
      toFun := fun v => twistVec γ r v ᵥ* (u : Matrix n n L)
      invFun := fun w i => γ.symm ((w ᵥ* (↑u⁻¹ : Matrix n n L)) (r i))
      left_inv := fun v => by
        funext i
        change γ.symm (((twistVec γ r v ᵥ* (u : Matrix n n L)) ᵥ*
          (↑u⁻¹ : Matrix n n L)) (r i)) = v i
        rw [vecMul_vecMul, huu, vecMul_one]
        simp [twistVec]
      right_inv := fun w => by
        have h : twistVec γ r (fun i => γ.symm ((w ᵥ* (↑u⁻¹ : Matrix n n L)) (r i))) =
            w ᵥ* (↑u⁻¹ : Matrix n n L) := by
          funext j
          simp [twistVec]
        change twistVec γ r _ ᵥ* (u : Matrix n n L) = w
        rw [h, vecMul_vecMul, huu', vecMul_one]
      map_add' := fun v w => by
        have h : twistVec γ r (v + w) = twistVec γ r v + twistVec γ r w := by
          funext j
          simp [twistVec]
        change twistVec γ r (v + w) ᵥ* (u : Matrix n n L) = _
        rw [h, add_vecMul] }
    map_smul' := fun c v => by
      have h : twistVec γ r (c • v) = γ c • twistVec γ r v := by
        funext j
        simp [twistVec]
      change twistVec γ r (c • v) ᵥ* (u : Matrix n n L) = γ c • (twistVec γ r v ᵥ* _)
      rw [h, smul_vecMul] }, fun A v => ?_⟩
  change twistVec γ r (v ᵥ* ψ A) ᵥ* (u : Matrix n n L) =
    (twistVec γ r v ᵥ* (u : Matrix n n L)) ᵥ* A
  have hA : twistMat γ r (ψ A) = (u : Matrix n n L) * A * (↑u⁻¹ : Matrix n n L) := hu A
  rw [twistVec_vecMul, hA, vecMul_vecMul, vecMul_vecMul, mul_assoc, mul_assoc, huu', mul_one]

end Lift

section Card

variable {K L : Type*} [Field K] [Field L] [Finite K]

omit [Field K] [Finite K] in
theorem card_matrix_fin (k : ℕ) :
    Nat.card (Matrix (Fin k) (Fin k) K) = Nat.card K ^ (k * k) := by
  change Nat.card (Fin k → Fin k → K) = _
  rw [Nat.card_fun, Nat.card_fun, Nat.card_fin, ← pow_mul]

/-- Isomorphic matrix algebras over isomorphic finite fields have the same degree. -/
theorem degree_eq {a b : ℕ} (γ : K ≃+* L)
    (ψ : Matrix (Fin b) (Fin b) L ≃+* Matrix (Fin a) (Fin a) K) : a = b := by
  have _ : Finite L := Finite.of_equiv K γ.toEquiv
  have h := Nat.card_congr ψ.toEquiv
  rw [card_matrix_fin, card_matrix_fin, ← Nat.card_congr γ.toEquiv] at h
  have h2 : 1 < Nat.card K := Finite.one_lt_card
  exact (Nat.mul_self_inj.mp (Nat.pow_right_injective h2 h)).symm

end Card

end GI.Auxiliary.SingleExponential.Components.Synchronization.Bridge
