module

public import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Effective.Conjugation
public import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Effective.Labels
public import GIReduce.Bound.Ordinary.TopPrincipal.Selection.Action.Plain
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.Spectral

@[expose] public section

/-!
# Testing a line permutation by an ambient intertwining relation

The fourth tensor action in the input basis conjugates the ordered
spectral projectors. Its test agrees with the right action on the
line labels even when the refinement changes the lift by a scalar.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Chief

open GI.FiniteAlgebra GI.Vector.Coordinates Module
open Decompose Decompose.Effective FourthPower
open scoped TensorProduct Kronecker

attribute [local instance] FourthPower.spaceGroup FourthPower.spaceModule

private theorem unit_cancel {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (c : Kˣ) (x y : End K V) : (c : K) • x = (c : K) • y ↔ x = y :=
  (smul_right_injective _ c.ne_zero).eq_iff

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} [Nontrivial N.V] (C : N.Chief)
    (j : C.otherSlots) (g : N.G)

def fourthMotion : End N.powerBase.K
    (Space N.powerBase.K (Fin (C.nativeDim j.val) → N.powerBase.K)) :=
  ((projectiveFour (C.slotMotion j)).act g).toLinearMap

set_option maxHeartbeats 580000 in
theorem native_intertwines (X Y : End N.powerBase.K
    (Space N.powerBase.K (Fin (C.nativeDim j.val) → N.powerBase.K))) :
    fourOp (N.powerBase.representation.act g) * onFourth (C.nativeMap j.val) X =
      onFourth (C.nativeMap j.val) Y * fourOp (N.powerBase.representation.act g) ↔
    C.fourthMotion j g * X =
      Y * C.fourthMotion j g := by
  let a := (C.nativeMotion j.val).act g
  let u := a.toLinearMap
  let v := a.symm.toLinearMap
  let ρ := N.powerBase.representation
  let f := C.nativeMap j.val
  have hf : ∀ t, f (u * t * v) = ρ.act g * f t * ρ.act g⁻¹ :=
    C.native_realizes g j.val
  have huv : u * v = 1 := LinearMap.ext fun x => a.apply_symm_apply x
  have hvu : v * u = 1 := LinearMap.ext fun x => a.symm_apply_apply x
  have hab : ρ.act g * ρ.act g⁻¹ = 1 := by
    apply LinearMap.ext
    intro x
    change ρ.act g (ρ.act g⁻¹ x) = x
    rw [← ρ.act_mul,inv_mul_cancel,ρ.act_one]
  have hba : ρ.act g⁻¹ * ρ.act g = 1 := by
    apply LinearMap.ext
    intro x
    change ρ.act g⁻¹ (ρ.act g x) = x
    rw [← ρ.act_mul,mul_inv_cancel,ρ.act_one]
  obtain ⟨c,hc⟩ := C.slot_scale j (σ := C.nativeMotion j.val) rfl g
  have hs : C.fourthMotion j g =
      ((c ^ 4 : N.powerBase.Kˣ) : N.powerBase.K) • fourOp u :=
    LinearMap.ext (Normalized.fourth_scale _ _ c hc)
  rw [hs,smul_mul_assoc,mul_smul_comm,
    unit_cancel]
  exact fourth_test f hf (C.native_injective j.val) huv hvu hab hba X Y

theorem native_test (L : C.NativeLines j) (i k : L.I) :
    fourOp (N.powerBase.representation.act g) *
        onFourth (C.nativeMap j.val) (Units.matrix L.b i i) =
      onFourth (C.nativeMap j.val) (Units.matrix L.b k k) *
        fourOp (N.powerBase.representation.act g) ↔ L.labels.act i g = k :=
  (C.native_intertwines j g _ _).trans (L.intertwines i k g)

theorem four_matrix {F V R : Type} [Field F] [AddCommGroup V] [Module F V]
    [Fintype R] [DecidableEq R] (a : Basis R F V) (x : End F V) :
    let T := LinearMap.toMatrixAlgEquiv a x
    (T ⊗ₖ T) ⊗ₖ (T ⊗ₖ T) = LinearMap.toMatrixAlgEquiv (fourBasis a) (fourOp x) := by
  simp only [fourOp,squareOp,fourBasis,Spectrum.tensor_matrix]

open scoped Classical

def ambientAction (N : Frame.{0,0} p P d) (g : N.G) :=
  LinearMap.toMatrixAlgEquiv N.ambientBasis (N.powerBase.representation.act g)

set_option maxHeartbeats 570000 in
theorem plane_test (ha : 2 ≤ C.nativeDim j.val)
    (i k : Fin (C.planeRows j ha).length) :
    (moves N.ambientRows (ambientAction N g) ((C.planeRows j ha).get i)
      ((C.planeRows j ha).get k)).run arithmetic = true ↔
    (C.planeBasis j ha).labels.act (C.planeOrder j ha i) g = C.planeOrder j ha k := by
  rw [moves_run N.ambientRows_spec,ambientAction,four_matrix,C.planeRows_get,C.planeRows_get,
    ← map_mul,← map_mul,(LinearMap.toMatrixAlgEquiv (fourBasis N.ambientBasis)).injective.eq_iff]
  exact C.native_test j g (C.planeBasis j ha) _ _

end GI.Vector.Affine.Frame.Chief
