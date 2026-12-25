module

public import Isomorphism.LogSquared.LeafRAM.ComposeCopies
public import Mathlib.LinearAlgebra.TensorProduct.Basis

@[expose] public section

/-! # Expanding scalars preserves the original permutation source -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 3000

namespace GI.Vector.Source

open GI.FiniteAlgebra

variable {p : ℕ} [Fact p.Prime] {H D E V W I : Type} [Group H] [Group D] [Group E]
    [AddCommGroup V] [Module (ZMod p) V] [AddCommGroup W] [Module (ZMod p) W]
    {ρ : LinearRight (ZMod p) D V} {σ : LinearRight (ZMod p) E W}

namespace Copies

open scoped TensorProduct

variable [Fintype I] {L : Type} [Field L] [Algebra (ZMod p) L]
    (B : Module.Basis I (ZMod p) L)

/-- Coordinates of a tensor in a basis of the scalar extension. -/
noncomputable def expand :
    (I → V) →ₗ[ZMod p] (L ⊗[ZMod p] V) where
  toFun x := ∑ i, B i ⊗ₜ[ZMod p] x i
  map_add' x y := by simp only [Pi.add_apply,TensorProduct.tmul_add,Finset.sum_add_distrib]
  map_smul' a x := by simp only [Pi.smul_apply,TensorProduct.tmul_smul, RingHom.id_apply,
    Finset.smul_sum]

theorem expand_onto : Function.Surjective (expand (V := V) B) := by
  intro x
  obtain ⟨c,h⟩ := TensorProduct.eq_repr_basis_left B x
  refine ⟨fun i => c i,?_⟩
  rw [Finsupp.sum_fintype _ _ (fun i => TensorProduct.tmul_zero _ _)] at h
  exact h

/-- Apply scalar extension with the usual action on simple tensors. A
subsequent projection may be composed before invoking simplicity. -/
noncomputable def scalar (ρ : LinearRight (ZMod p) D V)
    (τ : LinearRight (ZMod p) D (L ⊗[ZMod p] V))
    (h : ∀ (g : D) (a : L) (v : V),
      τ.act g (a ⊗ₜ[ZMod p] v) = a ⊗ₜ[ZMod p] ρ.act g v) : Copies I ρ τ where
  domain := ⊤
  project := expand B
  onto := by rw [Submodule.map_top,LinearMap.range_eq_top.mpr (expand_onto B)]
  lift := by
    have follow (g : D) : Follows ρ τ ⊤ (expand B) g g := by
      intro x _
      refine ⟨Submodule.mem_top,?_⟩
      change (∑ i, B i ⊗ₜ[ZMod p] ρ.act g (x i)) = τ.act g (∑ i, B i ⊗ₜ[ZMod p] x i)
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => (h g (B i) (x i)).symm
    exact fun g => ⟨g,follow g,follow g⁻¹⟩

end Copies

end GI.Vector.Source
