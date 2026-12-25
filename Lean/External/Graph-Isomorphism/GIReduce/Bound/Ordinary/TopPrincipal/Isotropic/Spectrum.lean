module

public import Mathlib.LinearAlgebra.Eigenspace.Pi
public import Mathlib.LinearAlgebra.Eigenspace.Semisimple
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Separable

@[expose] public section

/-!
# Simultaneous eigenvectors over finite fields

The polynomial that vanishes on the field is a product of distinct
linear factors. Its vanishing on each operator gives semisimplicity
and a direct decomposition into eigenspaces.
-/

noncomputable section

namespace GI.Vector.Coordinates.Isotropic

open Module Polynomial

variable {F V I : Type} [Field F] [AddCommGroup V] [Module F V]

private theorem ker_prod (f : End F V) (s : Finset F) :
    LinearMap.ker (aeval f (∏ a ∈ s, (X - C a))) ≤ ⨆ a : F, f.eigenspace a := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro v hv
    have h : v = 0 := by simpa [LinearMap.mem_ker] using hv
    rw [h]
    exact zero_mem _
  | @insert a s ha ih =>
    have hc : IsCoprime (X - C a) (∏ b ∈ s, (X - C b)) :=
      IsCoprime.prod_right fun b hb =>
        isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr (show a ≠ b from
          fun h => ha (h.symm ▸ hb))).isUnit
    rw [Finset.prod_insert ha, ← sup_ker_aeval_eq_ker_aeval_mul_of_coprime f hc]
    refine sup_le ?_ ih
    refine le_trans ?_ (le_iSup f.eigenspace a)
    intro v hv
    simpa only [LinearMap.mem_ker, map_sub, aeval_X, aeval_C, LinearMap.sub_apply,
      Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, one_apply_eq_self, sub_eq_zero,
      End.mem_eigenspace_iff] using hv

private theorem annihilate [Fintype F] (f : End F V) (hf : f ^ (Nat.card F - 1) = 1) :
    aeval f (∏ a : F, (X - C a)) = 0 := by
  have hn : 1 < Fintype.card F := Fintype.one_lt_card
  have hm : (X ^ Fintype.card F - X : F[X]).Monic :=
    monic_X_pow_sub (by rw [degree_X]; exact_mod_cast hn)
  have hc : (X ^ Fintype.card F - X : F[X]).roots.card =
      (X ^ Fintype.card F - X : F[X]).natDegree := by
    rw [FiniteField.roots_X_pow_card_sub_X, ← Finset.card_def, Finset.card_univ,
      Polynomial.natDegree_X_pow_sub_X hn]
  have he := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm hc
  rw [FiniteField.roots_X_pow_card_sub_X] at he
  change (∏ a : F, (X - C a)) = _ at he
  rw [Nat.card_eq_fintype_card] at hf
  rw [he, map_sub, map_pow, aeval_X, sub_eq_zero]
  calc
    f ^ Fintype.card F = f ^ (Fintype.card F - 1 + 1) := by
      rw [Nat.sub_add_cancel hn.le]
    _ = f := by rw [pow_succ, hf, one_mul]

variable [Finite F] [FiniteDimensional F V]

theorem eigenbasis (T : I → End F V) (hc : ∀ i j, Commute (T i) (T j))
    (hp : ∀ i, T i ^ (Nat.card F - 1) = 1) :
    ∃ (J : Type) (b : Basis J F V) (l : I → J → F),
      ∀ i j, T i (b j) = l i j • b j := by
  classical
  let _ := Fintype.ofFinite F
  have hs : ∀ i, (T i).IsFinitelySemisimple := by
    intro i
    exact (End.isSemisimple_of_squarefree_aeval_eq_zero
      (separable_prod_X_sub_C_iff.mpr (Function.injective_id : Function.Injective (@id F))).squarefree
      (annihilate (T i) (hp i))).isFinitelySemisimple
  have hd (i : I) : ⨆ a : F, (T i).maxGenEigenspace a = ⊤ := by
    have h := ker_prod (T i) Finset.univ
    rw [annihilate (T i) (hp i), LinearMap.ker_zero, top_le_iff] at h
    exact (hs i).iSup_maxGenEigenspace_eq_top_iff.mpr h
  have ht := End.iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute
    T (fun i j _ => hc i j) hd
  let D : Set V := {v | ∀ i, ∃ a : F, T i v = a • v}
  have hsp : Submodule.span F D = ⊤ := by
    rw [← top_le_iff, ← ht]
    refine iSup_le fun χ v hv => Submodule.subset_span (show v ∈ D from fun i => ⟨χ i, ?_⟩)
    apply End.mem_eigenspace_iff.mp
    rw [← (hs i).maxGenEigenspace_eq_eigenspace]
    exact (iInf_le (fun j => (T j).maxGenEigenspace (χ j)) i : _ ≤ _) hv
  obtain ⟨s, hsD, hspan, hli⟩ := exists_linearIndependent F D
  let b : Basis s F V := Basis.mk hli (by rw [Subtype.range_coe, hspan, hsp])
  have hev (i : I) (j : s) : ∃ a : F, T i (b j) = a • b j := by
    rw [show b j = j.val from Basis.mk_apply _ _ _]
    exact hsD j.property i
  choose l hl using hev
  exact ⟨s, b, l, hl⟩

end GI.Vector.Coordinates.Isotropic
