module

public import Mathlib.LinearAlgebra.RootSystem.GeckConstruction.Lemmas

@[expose] public section

/-!
# Short roots in an embedded G₂

The roots pairing nontrivially with the distinguished short root are
in the twelve-element subsystem. Moving by the short root along a
root string forces the initial pairing to be odd.
-/

namespace GI.Geck.Bruhat.Mixed

open RootPairing RootPairing.EmbeddedG2 Set

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
  {P : RootPairing ι ℤ M N} [Finite ι] [P.EmbeddedG2]

theorem short_mem {k : ι} (hk : P.pairing k (short P) ≠ 0) :
    P.root k ∈ allRoots P := by
  have : Module.IsReflexive ℤ M := .of_isPerfPair P.toLinearMap
  by_contra h
  exact hk (P.isOrthogonal_iff_pairing_eq_zero.mp (isOrthogonal_short_and_long P h).1)

theorem short_values {k : ι} (h : P.root k ≠ shortRoot P) (h' : P.root k ≠ -shortRoot P) :
    P.pairing k (short P) ∈ ({-3, -1, 0, 1, 3} : Set ℤ) := by
  by_cases h0 : P.pairing k (short P) = 0
  · simp [h0]
  have hk := short_mem h0
  simp only [List.mem_cons,List.not_mem_nil,or_false,h,h',false_or] at hk
  rw [← P.root_coroot'_eq_pairing]
  rcases hk with e | e | e | e | e | e | e | e | e | e <;>
    rw [e] <;> norm_num [shortAddLongRoot_eq,twoShortAddLongRoot_eq,threeShortAddLongRoot_eq,
      threeShortAddTwoLongRoot_eq,shortRoot,longRoot]

theorem odd_pairing {k l : ι} (hk : P.root l = P.root k + shortRoot P) :
    P.pairing k (short P) ∈ ({-3, -1, 1} : Set ℤ) ∧
    P.root k ∈ Submodule.span ℤ {longRoot P, shortRoot P} := by
  have : Module.IsReflexive ℤ M := .of_isPerfPair P.toLinearMap
  have : HasUniqueDiv M := .of_isTorsionFree ℤ M
  have h₁ := P.linearIndependent_of_add_mem_range_root'
    (i := k) (j := short P) ⟨l,hk⟩
  have h₂ := P.linearIndependent_of_sub_mem_range_root
    (i := l) (j := short P) ⟨k,by rw [hk,add_sub_cancel_right]⟩
  obtain ⟨hne,hn⟩ := (IsReduced.linearIndependent_iff _).mp h₁
  obtain ⟨hne',hn'⟩ := (IsReduced.linearIndependent_iff _).mp h₂
  have h₃ := short_values (P.root.injective.ne hne) hn
  have h₄ := short_values (P.root.injective.ne hne') hn'
  have e : P.pairing l (short P) = P.pairing k (short P) + 2 := by
    rw [← P.root_coroot'_eq_pairing,hk,map_add]
    simp [shortRoot]
  have ho : P.pairing k (short P) ∈ ({-3, -1, 1} : Set ℤ) := by
    simp only [mem_insert_iff,mem_singleton_iff] at h₃ h₄ ⊢
    omega
  refine ⟨ho,mem_span_of_mem_allRoots P (short_mem ?_)⟩
  simp only [mem_insert_iff,mem_singleton_iff] at ho
  omega

end GI.Geck.Bruhat.Mixed
