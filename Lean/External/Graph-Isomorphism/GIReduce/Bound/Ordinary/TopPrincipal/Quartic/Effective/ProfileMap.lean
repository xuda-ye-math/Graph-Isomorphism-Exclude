module

public import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Effective.Ordered
public import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Effective.FourthMap

@[expose] public section

/-!
# Spectral programs using only matrices in the ambient space

Take one nonzero lift in the image algebra for each section element.
A scalar multiple of a lift changes a profile by a known power of
that scalar. Consequently the resulting queries can be ordered and
run on the full fourth power.
-/

noncomputable section

namespace GI.Vector.Coordinates.Decompose.Effective.Spectrum

open Module GI.FiniteAlgebra GI.Vector.Affine.Frame Isotropic
open scoped TensorProduct

variable {F V W : Type} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] [FiniteDimensional F V] [FiniteDimensional F W]
    (f : End F V →ₐ[F] End F W)

def factor (z : Profile) (c : Fˣ) : Fˣ :=
  (c ^ z.a * c ^ z.b) * (c ^ z.c * c ^ z.d)

theorem profile_image (z : Profile) (c : Fˣ) (A : End F V) :
    z.op ((c : F) • f A) = (factor z c : F) • FourthPower.onFourth f (z.op A) := by
  simp only [Profile.op,factor,Units.val_mul,Units.val_pow_eq_pow_val,FourthPower.onFourth_apply,
    smul_pow,map_pow,TensorProduct.map_smul_left,TensorProduct.map_smul_right,smul_smul]
  congr 1
  ac_rfl

variable {I R Y : Type} [Fintype R] [DecidableEq R] [Fintype Y] [DecidableEq Y]
    (a : Basis R F V) (b : Basis Y F W)

def actionMap : Matrix (Four R) (Four R) F →ₐ[F] Matrix (Four Y) (Four Y) F :=
  (LinearMap.toMatrixAlgEquiv (fourBasis b)).toAlgHom.comp
    ((FourthPower.onFourth f).comp (LinearMap.toMatrixAlgEquiv (fourBasis a)).symm.toAlgHom)

theorem actionMap_apply (x : End F (FourthPower.Space F V)) :
    actionMap f a b (LinearMap.toMatrixAlgEquiv (fourBasis a) x) =
      LinearMap.toMatrixAlgEquiv (fourBasis b) (FourthPower.onFourth f x) := by
  exact congrArg (fun w => LinearMap.toMatrixAlgEquiv (fourBasis b)
    (FourthPower.onFourth f w)) ((LinearMap.toMatrixAlgEquiv (fourBasis a)).symm_apply_apply x)

theorem actionMap_injective (hf : Function.Injective f) :
    Function.Injective (actionMap f a b) :=
  (LinearMap.toMatrixAlgEquiv (fourBasis b)).injective.comp
    ((FourthPower.onFourth_injective _ hf).comp (LinearMap.toMatrixAlgEquiv (fourBasis a)).symm.injective)

variable (hf : Function.Injective f) (r : ℕ) [Fact r.Prime]
    (A : I → End F V) (M : I → Matrix R R F) (Q : I → Matrix Y Y F)
    (rs : List R) (ys : List Y) (hr : Listing rs) (hy : Listing ys)
    (hM : ∀ i, M i = LinearMap.toMatrixAlgEquiv a (A i))
    (c : I → Fˣ) (hQ : ∀ i, Q i = LinearMap.toMatrixAlgEquiv b ((c i : F) • f (A i)))

include hM c hQ hr hy in
theorem profile_matrix (z : Profile) (i : I) :
    operator ys z (Q i) =
      (factor z (c i) : F) • actionMap f a b (operator rs z (M i)) := by
  rw [hM,hQ,operator_matrix rs a hr,operator_matrix ys b hy,
    actionMap_apply,profile_image,map_smul]

def familyEmbedding : Embedding (family rs r M) (family ys r Q) where
  map := actionMap f a b
  injective := actionMap_injective f a b hf
  scalar ij := factor (plane r).1 (c ij.1) * factor (plane r).2 (c ij.2)
  eq ij := by
    have h := profile_matrix f a b A M Q rs ys hr hy hM c hQ
    rw [family,family,tabulate_eq _ hr.prod.prod,tabulate_eq _ hy.prod.prod,
      h,h,smul_mul_assoc,mul_smul_comm,smul_smul,Units.val_mul,map_mul]

end GI.Vector.Coordinates.Decompose.Effective.Spectrum
