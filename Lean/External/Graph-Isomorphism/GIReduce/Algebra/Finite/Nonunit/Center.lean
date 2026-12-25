module

public import GIReduce.Algebra.Finite.Nonunit.Grow

@[expose] public section

/-!
# The terminal commutative subalgebra

The centralizer of a maximal commuting space equals that space and
is its own centralizer. Comparing basis lengths decides whether
the ambient algebra is exhausted.
-/

noncomputable section

namespace GI.FiniteAlgebra.Nonunit

open Module

variable {K B : Type*} [Field K] [DecidableEq K] [Ring B] [Algebra K B] {n : ℕ}
  (b : Basis (Fin n) K B)

def terminal := center K (roster b)

def degree := (centralRows b (roster b).get).length

def basis : Basis (Fin (degree b)) K (terminal b) := centralBasis b (roster b).get

theorem degree_le : degree b ≤ n := (centralRows_correct b (roster b).get).1

theorem degree_eq : degree b = finrank K (terminal b) :=
  ((finrank_eq_card_basis (basis b)).trans (Fintype.card_fin _)).symm

theorem commutative : IsMulCommutative (terminal b) := by
  apply isMulCommutative_iff.mpr
  intro x y
  apply Subtype.ext
  have h : rowSpan K (roster b) ≤ (commutatorMap K x.val).ker := by
    apply Submodule.span_le.mpr
    intro t ht
    exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr ((center_iff _ _).mp x.property t ht).symm)
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp (h ((roster_spec b).2.2 y.property)))

theorem self_centralizing (x : B)
    (h : ∀ z : terminal b, x * z.val = z.val * x) : x ∈ terminal b := by
  apply (center_iff _ _).mpr
  intro y hy
  have hm : y ∈ terminal b := (center_iff _ _).mpr fun z hz => (roster_spec b).2.1 z hz y hy
  exact (h ⟨y,hm⟩).symm

theorem full_iff : degree b = n ↔ Function.Surjective (terminal b).val := by
  let _ := Module.Finite.of_basis b
  have hf : n = finrank K B := ((finrank_eq_card_basis b).trans (Fintype.card_fin _)).symm
  rw [degree_eq]
  constructor
  · intro h
    have ht : (terminal b).toSubmodule = ⊤ := Submodule.eq_top_of_finrank_eq (h.trans hf)
    intro y
    exact ⟨⟨y,show y ∈ (terminal b).toSubmodule by rw [ht]; exact Submodule.mem_top⟩,rfl⟩
  · intro h
    have ht : (terminal b).toSubmodule = ⊤ := by
      apply top_unique
      intro y _
      obtain ⟨z,rfl⟩ := h y
      exact z.property
    change finrank K (terminal b).toSubmodule = _
    rw [ht,finrank_top]
    exact hf.symm

end GI.FiniteAlgebra.Nonunit
