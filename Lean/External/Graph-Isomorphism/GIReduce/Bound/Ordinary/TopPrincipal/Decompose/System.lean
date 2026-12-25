module

public import GIReduce.Bound.Ordinary.TopPrincipal.Decompose.Lifts
public import GIReduce.Bound.Ordinary.TopPrincipal.Formal.Tensor

@[expose] public section

/-!
# Full families of coordinate algebras

The index action is part of the input. The hypotheses concern only
embedded algebras, their commutation, normalization and generation.
The tensor action and all its local lifts are then constructed.
-/

noncomputable section

namespace GI.Vector.Coordinates.Decompose

open Module GI.FiniteAlgebra
open scoped TensorProduct

variable {X G U F : Type} [Field F] [Group G] [AddCommGroup U] [Module F U]
    (ρ : LinearRight F G U) (π : G →* Equiv.Perm X)
    (V : X → Type) [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)]

structure System where
  f : ∀ i, End F (V i) →ₐ[F] End F U
  hi : ∀ i, Function.Injective (f i)
  hc : ∀ i j, i ≠ j → ∀ a b, Commute (f i a) (f j b)
  hn : ∀ g i, (f (π g i)).range.map
    (LinearEquiv.conjAlgEquiv F (ρ.equiv g)).toAlgHom = (f i).range
  full : (⨆ i, (f i).range) = ⊤

namespace System

variable {ρ π V} (S : System ρ π V)

def lift (g : G) (i : X) : V (π g i) ≃ₗ[F] V i :=
  (lifts ρ π S.f S.hi S.hn).choose g i

def motion : TensorMotion F V G where
  π := π
  lift := S.lift
  one := (lifts ρ π S.f S.hi S.hn).choose_spec.1
  mul := (lifts ρ π S.f S.hi S.hn).choose_spec.2.1

theorem realizes (g : G) (i : X) (A : End F (V (π g i))) :
    S.f i (LinearEquiv.conjAlgEquiv F (S.lift g i) A) =
      ρ.onEnd.act g (S.f (π g i) A) :=
  (lifts ρ π S.f S.hi S.hn).choose_spec.2.2 g i A

theorem intertwines (g : G) (i : X) (A : End F (V (π g i))) (B : End F (V i))
    (h : S.f i B = ρ.onEnd.act g (S.f (π g i) A)) (x : V (π g i)) :
    S.lift g i (A x) = B (S.lift g i x) := by
  have he := S.hi i ((S.realizes g i A).trans h.symm)
  have hx := LinearMap.congr_fun he (S.lift g i x)
  change S.lift g i (A ((S.lift g i).symm (S.lift g i x))) = _ at hx
  rwa [LinearEquiv.symm_apply_apply] at hx

end System
end GI.Vector.Coordinates.Decompose
