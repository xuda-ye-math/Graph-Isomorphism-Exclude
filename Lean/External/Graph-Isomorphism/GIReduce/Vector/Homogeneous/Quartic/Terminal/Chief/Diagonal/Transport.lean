module

public import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Effective.FourthMap
public import GIReduce.Bound.Ordinary.Elementary.Coordinates.Regroup

@[expose] public section

/-!
# Transporting the fourth-power embedding

A change of the ambient representation that intertwines every
endomorphism also intertwines the induced action of the full tensor
endomorphism algebra. The statement concerns the entire space,
including arbitrary sums of decomposable operators and tensors.
-/

noncomputable section

namespace GI.Vector.Coordinates.Decompose.Diagonal

open Module GI.FiniteAlgebra GI.Vector.Affine.Frame
open FourthPower
open scoped TensorProduct

variable {K U V W : Type} [Field K]
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [Module K U] [Module K V] [Module K W]
    [FiniteDimensional K U] [FiniteDimensional K V] [FiniteDimensional K W]
    (f : End K U →ₐ[K] End K V) (g : End K U →ₐ[K] End K W)
    (e : V ≃ₗ[K] W) (h : ∀ a v, e (f a v) = g a (e v))

include h

theorem double_transport (t : End K (U ⊗[K] U)) (z : V ⊗[K] V) :
    TensorProduct.congr e e (doubleMap f t z) =
      doubleMap g t (TensorProduct.congr e e z) := by
  obtain ⟨a,rfl⟩ := pairEquiv.surjective t
  induction a using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add,map_add,map_add,LinearMap.add_apply,map_add,ha,hb,LinearMap.add_apply]
  | tmul a b =>
    rw [pair_apply,double_apply,double_apply]
    induction z using TensorProduct.inductionOn with
    | add z w hz hw => rw [map_add,map_add,map_add,map_add,hz,hw]
    | tmul x y =>
      rw [TensorProduct.map_tmul,TensorProduct.congr_tmul,TensorProduct.congr_tmul,
        TensorProduct.map_tmul,h,h]

theorem fourth_transport (t : End K (Space K U)) (z : Space K V) :
    fourth K e (onFourth f t z) =
      onFourth g t (fourth K e z) :=
  double_transport (doubleMap f) (doubleMap g) (TensorProduct.congr e e)
    (double_transport f g e h) t z

end GI.Vector.Coordinates.Decompose.Diagonal

