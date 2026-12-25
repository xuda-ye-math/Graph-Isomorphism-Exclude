module

public import GITheory.LogSquared.Classical.Weights
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

@[expose] public section

/-!
# A matrix basis on any irreducible character module

The joint eigenspace of an index z is the line through A z. To see
this, find an eigenvalue of the ratio with A z and use invariance of
the corresponding eigenspace. The character filters then give the
entire endomorphism algebra without a separate simplicity argument.
-/

namespace GI.LogSquared.Classical.Twist.Data
open Module

variable {U Z K V : Type*} [AddCommGroup U] [AddCommGroup Z] [Field K]
    [AddCommGroup V] [Module K V] (D : Data U Z K) (A : U → (V ≃ₗ[K] V))

def Simple (A : U → (V ≃ₗ[K] V)) : Prop :=
  ∀ S : Submodule K V, S ≠ ⊥ → (∀ w, ∀ x ∈ S, A w x ∈ S) → S = ⊤

variable [IsAlgClosed K] [Nontrivial V] [FiniteDimensional K V]

theorem weight_line (ha : D.Acts A) (hs : Simple A) (T : End K V) (z : U)
    (he : ∀ w, (A w).conj T = D.weight z w • T) :
    ∃ a : K, T = a • (A z).toLinearMap := by
  let B : End K V := (A z).symm.toLinearMap.comp T
  obtain ⟨a,h⟩ := B.exists_eigenvalue
  have mem (x : V) : x ∈ B.eigenspace a ↔ T x = a • A z x := by
    rw [Module.End.mem_eigenspace_iff]
    apply (A z).injective.eq_iff.symm.trans
    change (A z) ((A z).symm (T x)) = (A z) (a • x) ↔ _
    rw [LinearEquiv.apply_symm_apply,map_smul]
  have ht : B.eigenspace a = ⊤ := by
    apply hs _ (Module.End.hasEigenvalue_iff.mp h)
    intro w x hx
    rw [mem] at hx ⊢
    have hw := DFunLike.congr_fun (he w) (A w x)
    rw [LinearEquiv.conj_apply_apply,LinearEquiv.symm_apply_apply,LinearMap.smul_apply,
      hx,map_smul,D.commutes A ha,smul_comm a] at hw
    have hn : D.weight z w ≠ 0 := Units.ne_zero _
    exact (smul_right_injective V hn hw).symm
  exact ⟨a,LinearMap.ext fun x => (mem x).mp (by rw [ht]; exact Submodule.mem_top)⟩

variable [Fintype U]

theorem full_span (ha : D.Acts A) (hs : Simple A) (hc : (Fintype.card U : K) ≠ 0) :
    Submodule.span K (Set.range fun z => (A z).toLinearMap) = ⊤ := by
  rw [eq_top_iff]
  intro T _
  let S := Submodule.span K (Set.range fun z => (A z).toLinearMap)
  have h : (Fintype.card U : K) • T ∈ S := by
    rw [← D.rebuild A ha T]
    apply Submodule.sum_mem
    intro z _
    obtain ⟨a,he⟩ := D.weight_line A ha hs _ z (D.component_eigen A ha T z)
    rw [he]
    exact S.smul_mem _ (Submodule.subset_span ⟨z,rfl⟩)
  simpa only [inv_smul_smul₀ hc] using S.smul_mem (Fintype.card U : K)⁻¹ h

noncomputable def matrixBasis (ha : D.Acts A) (hs : Simple A) (hc : (Fintype.card U : K) ≠ 0) :
    Basis U K (End K V) :=
  Basis.mk (D.independent A ha) (D.full_span A ha hs hc).ge

theorem dimension (ha : D.Acts A) (hs : Simple A) (hc : (Fintype.card U : K) ≠ 0) :
    Fintype.card U = (finrank K V)^2 := by
  rw [sq,← Module.finrank_linearMap K K V V]
  exact (finrank_eq_card_basis (D.matrixBasis A ha hs hc)).symm

end GI.LogSquared.Classical.Twist.Data

