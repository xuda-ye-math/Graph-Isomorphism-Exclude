module

public import GITheory.Vector.Affine.Principal.Eigen
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

@[expose] public section

/-!
# Scalar commutators on a central character space

For an additive parameter group the multiplier of a projective action
is obtained by applying a character to a biadditive cocycle. The
commutator characters distinguish indices. This permits the use of
joint eigenvectors directly on the restricted module.
-/

namespace GI.LogSquared.Classical.Twist
open Module Multiplicative

variable {U Z K : Type*} [AddCommGroup U] [AddCommGroup Z] [Field K]

structure Data (U Z K : Type*) [AddCommGroup U] [AddCommGroup Z] [Field K] where
  c : U →+ U →+ Z
  χ : Multiplicative Z →* Kˣ
  detect : ∀ z : U, z ≠ 0 → ∃ w, χ (ofAdd (c w z - c z w)) ≠ 1

namespace Data
variable (D : Data U Z K)

def phase (z w : U) : K := ↑(D.χ (ofAdd (D.c z w)))

def weight (z w : U) : K := ↑(D.χ (ofAdd (D.c w z - D.c z w)))

theorem weight_mul (z w : U) :
    D.weight z w * D.phase z w = D.phase w z := by
  unfold weight phase
  rw [← Units.val_mul,← map_mul,← ofAdd_add,sub_add_cancel]

theorem distinct : Function.Injective D.weight := by
  intro z t h
  by_contra he
  obtain ⟨w,hw⟩ := D.detect (z-t) (sub_ne_zero.mpr he)
  have hwt : D.χ (ofAdd (D.c w z - D.c z w)) = D.χ (ofAdd (D.c w t - D.c t w)) :=
    Units.ext (congrFun h w)
  apply hw
  rw [map_sub (D.c w),map_sub D.c,AddMonoidHom.sub_apply,sub_sub_sub_comm,
    ofAdd_sub,map_div,hwt,div_self']

variable {V : Type*} [AddCommGroup V] [Module K V] (A : U → (V ≃ₗ[K] V))

def Acts : Prop := ∀ z w : U, ∀ x : V, A z (A w x) = D.phase z w • A (z+w) x

theorem commutes (ha : Acts D A) (z w : U) (x : V) :
    A w (A z x) = D.weight z w • A z (A w x) := by
  rw [ha,ha,smul_smul,weight_mul,add_comm w z]

theorem eigen (ha : Acts D A) (z w : U) :
    (A w).conj (A z).toLinearMap = D.weight z w • (A z).toLinearMap := by
  apply LinearMap.ext
  intro x
  obtain ⟨y,rfl⟩ := (A w).surjective x
  rw [LinearEquiv.conj_apply_apply,LinearEquiv.symm_apply_apply]
  exact commutes D A ha z w y

theorem independent [Nontrivial V] (ha : Acts D A) :
    LinearIndependent K (fun z => (A z).toLinearMap) := by
  have hn (z : U) : (A z).toLinearMap ≠ 0 := by
    obtain ⟨x,hx⟩ := exists_ne (0 : V)
    intro he
    exact hx ((A z).injective ((DFunLike.congr_fun he x).trans (map_zero _).symm))
  exact GI.Vector.Affine.Slots.joint_independent (fun w => (A w).conj.toLinearMap)
    _ D.weight hn (distinct D) (eigen D A ha)

theorem size [Nontrivial V] [FiniteDimensional K V] [Finite U] (ha : Acts D A) :
    Nat.card U ≤ (finrank K V)^2 := by
  let _ := Fintype.ofFinite U
  rw [Nat.card_eq_fintype_card,sq,← Module.finrank_linearMap K K V V]
  exact (independent D A ha).fintype_card_le_finrank

end Data
end GI.LogSquared.Classical.Twist

