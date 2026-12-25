module

public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section

/-!
# Dimension of a join of commuting algebras

At each insertion the new join is contained in the range of a tensor
product. The multiplication map needs no injectivity assumption.
-/

noncomputable section

namespace GI.Vector.Coordinates.Decompose

open Module
open scoped TensorProduct

variable {F B : Type} [Field F] [Ring B] [Algebra F B] [Module.Finite F B]

private theorem step {A : Type} [Ring A] [Algebra F A] [Module.Finite F A]
    (f : A →ₐ[F] B) (C : Subalgebra F B) (hc : ∀ a b, Commute (f a) (C.val b)) :
    finrank F ↥(f.range ⊔ C) ≤ finrank F A * finrank F C := by
  let k : (A ⊗[F] C) →ₐ[F] B := Algebra.TensorProduct.lift f C.val hc
  have hs : f.range ⊔ C ≤ k.range := by
    apply sup_le
    · rintro _ ⟨a,rfl⟩
      exact ⟨a ⊗ₜ[F] 1,by
        change k (a ⊗ₜ[F] 1) = f a
        unfold k
        rw [Algebra.TensorProduct.lift_tmul,map_one,mul_one]⟩
    · intro b hb
      exact ⟨1 ⊗ₜ[F] (⟨b,hb⟩ : C),by
        change k (1 ⊗ₜ[F] (⟨b,hb⟩ : C)) = b
        unfold k
        rw [Algebra.TensorProduct.lift_tmul,map_one,one_mul]
        rfl⟩
  rw [← Module.finrank_tensorProduct]
  exact (Submodule.finrank_mono
    (show (f.range ⊔ C : Subalgebra F B).toSubmodule ≤ k.range.toSubmodule from hs)).trans
    (LinearMap.finrank_range_le k.toLinearMap)

variable {X : Type} {A : X → Type} [∀ i, Ring (A i)] [∀ i, Algebra F (A i)]
    [∀ i, Module.Finite F (A i)] [Nontrivial B]

private theorem finrank_join_aux (f : ∀ i, A i →ₐ[F] B)
    (hc : ∀ i j, i ≠ j → ∀ a b, Commute (f i a) (f j b)) (s : Finset X) :
    finrank F ↥(⨆ i ∈ s, (f i).range) ≤ ∏ i ∈ s, finrank F (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [show (⨆ i ∈ (∅ : Finset X), (f i).range) = ⊥ by simp,Finset.prod_empty,
      Subalgebra.finrank_bot]
  | @insert i s hi ih =>
    let C := ⨆ j ∈ s, (f j).range
    have hC : C ≤ Subalgebra.centralizer F ((f i).range : Set B) := by
      refine iSup_le fun j => iSup_le fun hj => ?_
      rintro _ ⟨b,rfl⟩
      apply (Subalgebra.mem_centralizer_iff F).mpr
      rintro _ ⟨a,rfl⟩
      exact hc i j (by rintro rfl; exact hi hj) a b
    have h : ∀ a b, Commute (f i a) (C.val b) := fun a b =>
      (Subalgebra.mem_centralizer_iff F).mp (hC b.property) _ ⟨a,rfl⟩
    rw [Finset.prod_insert hi,Finset.iSup_insert]
    exact (step (f i) C h).trans (Nat.mul_le_mul_left _ ih)

theorem finrank_join [Fintype X] (f : ∀ i, A i →ₐ[F] B)
    (hc : ∀ i j, i ≠ j → ∀ a b, Commute (f i a) (f j b)) :
    finrank F ↥(⨆ i, (f i).range) ≤ ∏ i, finrank F (A i) := by
  have h := finrank_join_aux f hc Finset.univ
  rw [show (⨆ i ∈ Finset.univ, (f i).range) = ⨆ i, (f i).range by simp] at h
  exact h

end GI.Vector.Coordinates.Decompose
