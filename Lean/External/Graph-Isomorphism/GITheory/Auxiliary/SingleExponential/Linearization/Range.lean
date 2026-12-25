module

public import GITheory.Auxiliary.SingleExponential.Linearization.Covariance

@[expose] public section

/-!
# Reading coefficients and units in the matrix image

Only actual coefficient matrices are sent through the algebra
isomorphism. Its restriction to the displayed range agrees with
the explicit linear evaluation on every such matrix.
-/

noncomputable section
set_option autoImplicit false
namespace GI.Auxiliary.SingleExponential.Linearization

open Module MulOpposite GI.Auxiliary.Radical GI.Auxiliary.Residue

variable {F W U : Type*} [Field F] [Ring W] [Algebra F W] [AddCommGroup U] [Module F U]
    {C : Subalgebra F W}

namespace Augmented

variable (A : Augmented C U)

open GI.Auxiliary.Projection

abbrev algebraRing {R : Type*} [Ring R] [Algebra F R] (B : Subalgebra F R) :
    Ring B := inferInstance

scoped instance subRing (D : Subalgebra F A.ambient) : Ring D := algebraRing D

def coeffEquiv : C ≃ₐ[F] A.coeff.range := AlgEquiv.ofInjective A.coeff A.faithful

theorem image_semisimple [IsSemisimpleRing C] : IsSemisimpleRing A.coeff.range :=
  A.coeffEquiv.toRingEquiv.isSemisimpleRing

theorem image_val (c : C) : (A.coeffEquiv c).val = A.coeff c := rfl

theorem coeff_inverse (x : A.coeff.range) :
    A.coeff (A.coeffEquiv.symm x) = x.val :=
  congrArg Subtype.val (A.coeffEquiv.apply_symm_apply x)

theorem read_inverse (x : A.coeff.range) :
    A.read x.val = (A.coeffEquiv.symm x).val :=
  (congrArg A.read (A.coeff_inverse x).symm).trans (A.read_coeff _)

theorem read_mem (x : A.ambient) (hx : x ∈ A.coeff.range) : A.read x ∈ C := by
  obtain ⟨c,rfl⟩ := hx
  rw [show A.coeff.toRingHom c = A.coeff c from rfl,A.read_coeff]
  exact c.property

theorem read_injective {x y : A.ambient} (hx : x ∈ A.coeff.range) (hy : y ∈ A.coeff.range)
    (eq : A.read x = A.read y) : x = y := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  change A.read (A.coeff a) = A.read (A.coeff b) at eq
  rw [A.read_coeff,A.read_coeff] at eq
  exact congrArg A.coeff (Subtype.ext eq)

def fromImage : A.coeff.range →ₐ[F] W := C.val.comp A.coeffEquiv.symm.toAlgHom

theorem fromImage_apply (x : A.coeff.range) : A.fromImage x = A.read x.val :=
  (A.read_inverse x).symm

variable [Finite A.ambient]

def readUnit (p : A.ambientˣ) (hp : p.val ∈ A.coeff.range) : Wˣ :=
  Units.map A.fromImage.toMonoidHom (restrictUnit A.coeff.range p hp)

theorem readUnit_val (p : A.ambientˣ) (hp : p.val ∈ A.coeff.range) :
    (A.readUnit p hp).val = A.read p.val := A.fromImage_apply ⟨_,hp⟩

theorem readUnit_mem (p : A.ambientˣ) (hp : p.val ∈ A.coeff.range) :
    (A.readUnit p hp).val ∈ C := by
  rw [A.readUnit_val]
  exact A.read_mem _ hp

end Augmented
end GI.Auxiliary.SingleExponential.Linearization
