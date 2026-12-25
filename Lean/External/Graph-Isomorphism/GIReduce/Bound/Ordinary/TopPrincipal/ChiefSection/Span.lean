module

public import GIReduce.Bound.Ordinary.TopPrincipal.ChiefSection.Basic
public import GITheory.Vector.Affine.Principal.Independent
public import GITheory.Auxiliary.Residue.Tensor
public import Mathlib.Algebra.Central.Basic
public import Mathlib.Algebra.Central.Matrix
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section

/-!
# Spanning the relative centralizer

The lower algebra commutes with a full matrix algebra. Linear
independence over the lower algebra gives a lower bound on the
dimension of the upper algebra. Factoring its spanning operators
gives the reverse bound using just the span of their second factors.
-/

namespace GI.Vector.Coordinates.ChiefSection

open GI.FiniteAlgebra GI.Vector.Affine GI.Auxiliary.Residue Module TensorProduct

variable {F V X : Type} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup X] [Module F X] [Module.Finite F V] [Module.Finite F X]
    {A B : Subalgebra F (End F V)} {m : ℕ}
    (hA : End F (Fin m → F) ≃ₐ[F] A) (hAB : A ≤ B)
    (f : End F X →ₐ[F] End F V) (hi : Function.Injective f)
    (hr : f.range = B ⊓ Subalgebra.centralizer F (A : Set (End F V)))

omit [Module.Finite F V] [Module.Finite F X] in
include hr in
theorem centralizes (a : End F V) (ha : a ∈ A) (x : End F X) : Commute a (f x) := by
  have hx : f x ∈ f.range := ⟨x,rfl⟩
  rw [hr] at hx
  exact (Subalgebra.mem_centralizer_iff F).mp hx.2 _ ha

include hA hAB hi hr in
theorem lower_bound [Nontrivial V] : finrank F A * finrank F (End F X) ≤ finrank F B := by
  have : NeZero m := by
    refine ⟨fun hm => ?_⟩
    subst m
    exact one_ne_zero (hA.symm.injective (Subsingleton.elim (hA.symm 1) (hA.symm 0)))
  let e := Matrix.toLinAlgEquiv'.trans hA
  let φ := (Subalgebra.inclusion hAB).comp e.toAlgHom
  let j := f.codRestrict B (by
    intro x
    have hx : f x ∈ f.range := ⟨x,rfl⟩
    rw [hr] at hx
    exact hx.1)
  have hj : Function.Injective j := fun _ _ h => hi (congrArg Subtype.val h)
  let b := finBasis F (End F X)
  have hli := b.linearIndependent.map' j.toLinearMap (LinearMap.ker_eq_bot.mpr hj)
  have hb := Slots.dimension φ (fun i => j (b i)) (fun i a => Subtype.ext
    (centralizes f hr _ (e a).property (b i)).eq) hli
  rw [Fintype.card_fin,e.toLinearEquiv.finrank_eq,mul_comm] at hb
  exact hb

include hA hAB hi hr in
theorem factor_span [Nontrivial V] {I : Type} (x : I → End F V) (y : I → End F X)
    (hx : B.toSubmodule = Submodule.span F (Set.range x))
    (hxy : ∀ i, ∃ a ∈ A, x i = a * f (y i)) : Submodule.span F (Set.range y) = ⊤ := by
  let Y := Submodule.span F (Set.range y)
  let t := times A.val.toLinearMap (f.toLinearMap.comp Y.subtype)
  have hle : B.toSubmodule ≤ t.range := by
    rw [hx]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    obtain ⟨a,ha,he⟩ := hxy i
    let z : Y := ⟨y i,Submodule.subset_span (Set.mem_range_self i)⟩
    refine ⟨(⟨a,ha⟩ : A) ⊗ₜ[F] z,?_⟩
    unfold t
    rw [times_pure]
    exact he.symm
  have hh := (Submodule.finrank_mono hle).trans (LinearMap.finrank_range_le t)
  rw [finrank_tensorProduct] at hh
  have hp := (lower_bound hA hAB f hi hr).trans hh
  apply Submodule.eq_top_of_finrank_eq
  exact le_antisymm (Submodule.finrank_le _) (Nat.le_of_mul_le_mul_left hp finrank_pos)

end GI.Vector.Coordinates.ChiefSection
