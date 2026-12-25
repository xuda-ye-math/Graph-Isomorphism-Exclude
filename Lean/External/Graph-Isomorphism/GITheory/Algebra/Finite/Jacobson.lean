module

public import GITheory.Algebra.Finite.DetFilter
public import Mathlib.RingTheory.Artinian.Ring
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.Norm.Defs

@[expose] public section

/-!
# The determinant filtration ends at the Jacobson radical

Nilpotence of the radical forces the determinant to be the constant one.
Conversely, evaluating this polynomial at one shows that every `1 + y*x`
is a unit. This is Jacobson's criterion. The determinant argument does
not need a Wedderburn decomposition or composition series as input.
-/

noncomputable section

namespace GI.FiniteAlgebra.Radical

open Module Polynomial Matrix

variable {A K ι : Type*} [Ring A] [Field K] [Fintype ι] [DecidableEq ι]
    (ρ : A →+* Matrix ι ι K)

def detHom : A[X] →* K[X] where
  toFun := detWord ρ
  map_one' := detWord_one ρ
  map_mul' := detWord_mul ρ

theorem D_nilpotent {x : A} (hx : IsNilpotent x) : D ρ x = 1 := by
  have h : IsUnit (atom 1 x) :=
    ((commute_X_pow (C x) 1).symm.isNilpotent_mul_right (hx.map C)).isUnit_one_add
  have hu : IsUnit (D ρ x) := by
    rw [← detWord_linear]
    exact h.map (detHom ρ)
  obtain ⟨c, _, hc⟩ := Polynomial.isUnit_iff.mp hu
  have he := D_const ρ x
  rw [← hc, coeff_C_zero] at he
  rw [← hc, he, map_one]

theorem D_eval_one (x : A) : eval 1 (D ρ x) = (ρ (1+x)).det := by
  change evalRingHom 1 _ = _
  rw [D, RingHom.map_det, map_add, map_one, map_add, map_one]
  congr 2
  apply Matrix.ext
  intro i j
  change eval 1 (X * C (ρ x i j)) = ρ x i j
  rw [eval_mul, eval_X, eval_C, one_mul]

theorem D_eq_one_of_agree {x : A} (h : Agree (Fintype.card ι + 1) (D ρ x) 1) :
    D ρ x = 1 := by
  ext i
  by_cases hi : i < Fintype.card ι + 1
  · exact h _ hi
  · rw [coeff_eq_zero_of_natDegree_lt ((D_degree ρ x).trans_lt (by omega)),
      coeff_one, ite_eq_right (by omega)]

variable [Algebra K A]

def regular (b : Basis ι K A) : A →+* Matrix ι ι K := (Algebra.leftMulMatrix b).toRingHom

theorem unit_of_D_eq_one (b : Basis ι K A) {x : A} (h : D (regular b) x = 1) :
    IsUnit (1+x) := by
  have hd := D_eval_one (regular b) x
  rw [h, eval_one] at hd
  have hu : IsUnit (Algebra.leftMulMatrix b (1+x)) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (hd ▸ isUnit_one)
  rw [Algebra.leftMulMatrix_apply, LinearMap.isUnit_toMatrix_iff, Algebra.lmul_isUnit_iff] at hu
  exact hu

theorem nilpotent_of_mem_jacobson [IsArtinianRing A] {x : A} (h : x ∈ Ring.jacobson A) :
    IsNilpotent x := by
  obtain ⟨k, hk⟩ := IsSemiprimaryRing.isNilpotent (R := A)
  have hx := Ideal.pow_mem_pow h k
  rw [hk] at hx
  exact ⟨k, hx⟩

theorem jacobson_criterion (b : Basis ι K A) (x : A) :
    x ∈ Ring.jacobson A ↔ ∀ y, D (regular b) (y*x) = 1 := by
  constructor
  · let : Module.Finite K A := Module.Finite.of_basis b
    let := IsArtinianRing.of_finite K A
    intro h y
    exact D_nilpotent _ (nilpotent_of_mem_jacobson ((Ring.jacobson A).mul_mem_left y h))
  · intro h
    rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_iff]
    intro y
    obtain ⟨z, hz⟩ := (unit_of_D_eq_one b (h y)).exists_left_inv
    refine ⟨z, ?_⟩
    rw [Ideal.mem_bot, sub_eq_zero, mul_assoc, add_comm]
    simpa only [mul_add, mul_one] using hz

theorem stages_eq_jacobson (b : Basis ι K A) (s : Stage (regular b) (Fintype.card ι)) :
    s.I = Ring.jacobson A := by
  ext x
  rw [s.mem, jacobson_criterion b]
  exact ⟨fun h y => D_eq_one_of_agree _ (h y), fun h y => by rw [h]; exact Agree.refl _ _⟩

theorem run_eq_jacobson (b : Basis ι K A) :
    (Stage.run (regular b) (Fintype.card ι)).I = Ring.jacobson A :=
  stages_eq_jacobson b _

end GI.FiniteAlgebra.Radical
