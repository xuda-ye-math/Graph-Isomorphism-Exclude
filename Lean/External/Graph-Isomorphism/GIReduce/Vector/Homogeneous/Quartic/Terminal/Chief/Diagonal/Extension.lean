module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.Diagonal.Transport
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.RowAction

@[expose] public section

/-!
# Identifying the extended ambient fourth power in the original basis

Extension along the identity field map is an isomorphism. It agrees
with the prescribed inclusion on the whole space, including sums
of arbitrary elementary tensors.
-/

noncomputable section

namespace GI.Vector.Coordinates.Decompose.Diagonal

open Module GI.FiniteAlgebra GI.Vector.Affine.Frame
open FourthPower
open scoped TensorProduct

open TensorProduct

variable (K V : Type) [Field K] [AddCommGroup V] [Module K V]

theorem same_field (v : Space K V) :
    fourth K (TensorProduct.lid K V).symm v = FourthPower.extend K K V v := by
  let e := (fourth K (TensorProduct.lid K V).symm).toLinearMap
  have he : e = FourthPower.extend K K V := by
    let b := Module.Free.chooseBasis K V
    apply ((b.tensorProduct b).tensorProduct (b.tensorProduct b)).ext
    rintro ⟨⟨i,j⟩,k,l⟩
    simp only [e,LinearEquiv.coe_toLinearMap,Basis.tensorProduct_apply,fourth,
      TensorProduct.congr_tmul,TensorProduct.lid_symm_apply]
    change _ = FourthPower.distribute K K V (1 ⊗ₜ[K] ((b i ⊗ₜ[K] b j) ⊗ₜ[K] (b k ⊗ₜ[K] b l)))
    simp only [FourthPower.distribute,LinearEquiv.trans_apply,
      AlgebraTensorModule.distribBaseChange_tmul,TensorProduct.congr_tmul]
  exact LinearMap.congr_fun he v

end GI.Vector.Coordinates.Decompose.Diagonal

namespace GI.Vector.Affine.Frame

open Module GI.Vector.Coordinates Decompose.Effective

attribute [local instance] FourthPower.spaceGroup FourthPower.spaceModule

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] (N : Frame.{0,0,0} p P d)

abbrev fourthRows := fourRows N.ambientRows

theorem fourthRows_spec : Listing N.fourthRows := N.ambientRows_spec.prod.prod

abbrev ambientFourthBasis :
    Basis (Four N.ambientIndex) N.powerBase.K N.Fourth := fourBasis N.ambientBasis

def fourthExtension : N.Fourth ≃ₗ[N.powerBase.K] N.ExtendedFourth N.powerBase.K :=
  fourth N.powerBase.K (TensorProduct.lid N.powerBase.K N.V).symm

theorem fourthExtension_apply (v : N.Fourth) :
    N.fourthExtension v = FourthPower.extend N.powerBase.K N.powerBase.K N.V v :=
  Decompose.Diagonal.same_field N.powerBase.K N.V v

end GI.Vector.Affine.Frame

