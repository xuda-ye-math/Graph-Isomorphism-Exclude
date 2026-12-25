module

public import GIReduce.Bound.Ordinary.TopPrincipal.Decompose.Decomposition

@[expose] public section

/-!
# Independent transport on a product of factors

A right action reads the source of a component at its output index. A
route specifies a different original group element for each output.
Only the sources, taken together, have to form a permutation.
-/

noncomputable section

namespace GI.Vector.Coordinates.Independent

open GI.FiniteAlgebra Module Equiv PiTensorProduct
open scoped TensorProduct

variable {F G U I : Type} [Field F] [Group G] [AddCommGroup U] [Module F U]
    {ρ : LinearRight F G U} {π : G →* Perm I}
    {V : I → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)]

structure Route (π : G →* Perm I) where
  source : Perm I
  letter : I → G
  place : ∀ i, π (letter i) i = source i

namespace Route

variable (w : Route π) (M : TensorMotion F V G) (hπ : M.π = π)

def retarget {a b c : I} (e : a = b) (T : V a ≃ₗ[F] V c) :
    V b ≃ₗ[F] V c := by
  subst b
  exact T

private theorem retarget_apply {a b c : I} (e : a = b) (T : V a ≃ₗ[F] V c)
    (v : ∀ j, V j) : retarget e T (v b) = T (v a) := by
  subst b
  rfl

def lift (hπ : M.π = π) (i : I) : V (w.source i) ≃ₗ[F] V i :=
  retarget ((congrArg (fun q : G →* Perm I => q (w.letter i) i) hπ).trans (w.place i))
    (M.lift (w.letter i) i)

def move (v : ∀ j, V j) (i : I) := M.move (w.letter i) v i

theorem lifted (v : ∀ j, V j) (i : I) :
    w.lift M hπ i (v (w.source i)) = w.move M v i :=
  retarget_apply _ _ _

def tensor (hπ : M.π = π) : (⨂[F] i, V i) ≃ₗ[F] (⨂[F] i, V i) :=
  permute F V w.source (w.lift M hπ)

theorem pure (v : ∀ j, V j) :
    w.tensor M hπ (tprod F v) = tprod F (w.move M v) := by
  rw [tensor,permute_tprod]
  exact congrArg (tprod F) (funext (w.lifted M hπ v))

variable [DecidableEq I]

theorem update (i : I) (v : ∀ j, V j) (x : V (w.source i)) :
    w.move M (Function.update v (w.source i) x) =
      Function.update (w.move M v) i (w.lift M hπ i x) := by
  funext j
  rw [← w.lifted M hπ]
  by_cases h : j = i
  · subst j
    rw [Function.update_self,Function.update_self]
  rw [Function.update_of_ne h,Function.update_of_ne (w.source.injective.ne h),w.lifted M hπ]

theorem slot_conj (i : I) (a : End F (V (w.source i))) :
    LinearEquiv.conjAlgEquiv F (w.tensor M hπ) (Decompose.slot F V (w.source i) a) =
      Decompose.slot F V i (LinearEquiv.conjAlgEquiv F (w.lift M hπ i) a) := by
  apply LinearMap.ext
  intro x
  obtain ⟨y,rfl⟩ := (w.tensor M hπ).surjective x
  change w.tensor M hπ (Decompose.slot F V (w.source i) a
    ((w.tensor M hπ).symm (w.tensor M hπ y))) = _
  rw [LinearEquiv.symm_apply_apply]
  induction y using PiTensorProduct.induction_on with
  | smul_tprod b v =>
    rw [map_smul,map_smul,map_smul,map_smul,Decompose.slot_pure,w.pure,w.pure,
      Decompose.slot_pure,w.update M hπ]
    have e : LinearEquiv.conjAlgEquiv F (w.lift M hπ i) a (w.move M v i) =
        w.lift M hπ i (a (v (w.source i))) := by
      rw [← w.lifted M hπ]
      change w.lift M hπ i (a ((w.lift M hπ i).symm
        (w.lift M hπ i (v (w.source i))))) = _
      rw [LinearEquiv.symm_apply_apply]
    rw [e]
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]

end Route

end GI.Vector.Coordinates.Independent

