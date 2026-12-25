module
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

public import GIReduce.Bound.Ordinary.TopPrincipal.Isotropic.Profile
public import Mathlib.LinearAlgebra.Contraction
public import Mathlib.RingTheory.TensorProduct.Finite

@[expose] public section

/-!
# Independent tensor operators

A tensor whose first two entries run through a matrix basis remains
independent when the other two entries are arbitrary nonzero factors.
We recover the coefficients by projecting on the left tensor factor.
-/

noncomputable section

namespace GI.Vector.Coordinates.Isotropic

open Module GI.Vector.Affine.Frame
open scoped TensorProduct

variable {F V I : Type} [Field F] [AddCommGroup V] [Module F V] [Fintype I]

private theorem indexed {W : Type} [AddCommGroup W] [Module F W]
    (b : Basis I F V) (Y : I → W) (hy : ∀ i, Y i ≠ 0) :
    LinearIndependent F (fun i => b i ⊗ₜ[F] Y i) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c h i
  have e := congrArg (TensorProduct.equivFinsuppOfBasisLeft b) h
  rw [map_sum, map_zero] at e
  have hf := DFunLike.congr_fun e i
  simp only [map_smul, Finset.sum_apply', Finsupp.smul_apply,
    TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply, Basis.repr_self,
    Finsupp.zero_apply] at hf
  rw [Finset.sum_eq_single i] at hf
  · rw [Finsupp.single_eq_same, one_smul] at hf
    exact (smul_eq_zero.mp hf).resolve_right (hy i)
  · intro j _ hj
    simp [hj]
  · simp

variable [FiniteDimensional F V]

private theorem weighted (b : Basis I F (End F V)) (Y : I → End F V)
    (hne : ∀ i, TensorProduct.map (b i) (Y i) ≠ 0) :
    LinearIndependent F (fun i => TensorProduct.map (b i) (Y i)) := by
  have hli := indexed b Y (fun i h => hne i (by rw [h, TensorProduct.map_zero_right]))
  let e := homTensorHomEquiv F V V V V
  exact hli.map' e.toLinearMap (LinearMap.ker_eq_bot.mpr e.injective)

def operators (u v : Profile) (b : Basis I F (End F V)) (i : I × I) :
    End F (FourthPower.Space F V) := u.op (b i.1) * v.op (b i.2)

theorem independent_operators (u v : Profile)
    (hu : u.a = 1) (hu' : u.b = 0) (hv : v.a = 0) (hv' : v.b = 1)
    (b : Basis I F (End F V)) (hne : ∀ i, operators u v b i ≠ 0) :
    LinearIndependent F (operators u v b) := by
  let b₂ := (b.tensorProduct b).map (homTensorHomEquiv F V V V V)
  let Y (i : I × I) := TensorProduct.map ((b i.1)^u.c * (b i.2)^v.c)
    ((b i.1)^u.d * (b i.2)^v.d)
  have h : operators u v b = fun i => TensorProduct.map (b₂ i) (Y i) := by
    funext ⟨i,j⟩
    simp only [operators, Profile.op, hu, hu', hv, hv', pow_one, pow_zero, b₂, Y,
      ← TensorProduct.map_mul, one_mul, mul_one, Basis.map_apply, Basis.tensorProduct_apply,
      homTensorHomEquiv_apply, TensorProduct.homTensorHomMap_apply]
  rw [h] at hne ⊢
  exact weighted b₂ Y hne

theorem number (b : Basis I F (End F V)) :
    Fintype.card (I × I) = finrank F (FourthPower.Space F V) := by
  rw [Fintype.card_prod, ← finrank_eq_card_basis b, finrank_linearMap, FourthPower.dimension]
  ring

end GI.Vector.Coordinates.Isotropic
