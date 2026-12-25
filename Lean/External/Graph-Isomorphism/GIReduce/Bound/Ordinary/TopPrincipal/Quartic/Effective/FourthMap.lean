module

public import GIReduce.Bound.Ordinary.TopPrincipal.Isotropic.Independence

@[expose] public section

/-!
# A faithful embedding on the fourth tensor power

The construction preserves the action of a simple tensor of linear
operators. Tensoring a left inverse proves injectivity, including
the one-dimensional case.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.FourthPower

open Module TensorProduct
open scoped TensorProduct

variable {F V W : Type} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] [FiniteDimensional F V] [FiniteDimensional F W]

def pairEquiv : End F V ⊗[F] End F V ≃ₐ[F] End F (V ⊗[F] V) :=
  AlgEquiv.ofBijective (Module.endTensorEndAlgHom (R := F) (A := F)
    (M := V) (N := V) (S := F)) (homTensorHomEquiv F V V V V).bijective

theorem pair_apply (a b : End F V) : pairEquiv (a ⊗ₜ[F] b) = TensorProduct.map a b := rfl

def doubleMap (f : End F V →ₐ[F] End F W) :
    End F (V ⊗[F] V) →ₐ[F] End F (W ⊗[F] W) :=
  pairEquiv.toAlgHom.comp
    ((Algebra.TensorProduct.map f f).comp pairEquiv.symm.toAlgHom)

variable (f : End F V →ₐ[F] End F W)

theorem double_apply (a b : End F V) :
    doubleMap f (TensorProduct.map a b) = TensorProduct.map (f a) (f b) := by
  rw [← pair_apply]
  change pairEquiv (Algebra.TensorProduct.map f f (pairEquiv.symm (pairEquiv _))) = _
  rw [AlgEquiv.symm_apply_apply,Algebra.TensorProduct.map_tmul,pair_apply]

theorem double_injective (hf : Function.Injective f) : Function.Injective (doubleMap f) := by
  obtain ⟨g,hg⟩ := f.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  have h : Function.Injective (Algebra.TensorProduct.map f f) := by
    apply Function.LeftInverse.injective (g := TensorProduct.map g g)
    intro x
    change ((TensorProduct.map g g).comp (TensorProduct.map f.toLinearMap f.toLinearMap)) x = _
    rw [← TensorProduct.map_comp,hg,TensorProduct.map_id]
    rfl
  exact pairEquiv.injective.comp (h.comp pairEquiv.symm.injective)

def onFourth : End F (Space F V) →ₐ[F] End F (Space F W) :=
  doubleMap (doubleMap f)

theorem onFourth_injective (hf : Function.Injective f) : Function.Injective (onFourth f) :=
  double_injective _ (double_injective _ hf)

theorem onFourth_apply (a b c d : End F V) :
    onFourth f (TensorProduct.map (TensorProduct.map a b) (TensorProduct.map c d)) =
      TensorProduct.map (TensorProduct.map (f a) (f b)) (TensorProduct.map (f c) (f d)) := by
  rw [onFourth,double_apply,double_apply,double_apply]

end GI.Vector.Affine.Frame.FourthPower
