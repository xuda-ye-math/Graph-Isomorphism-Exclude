module

public import GIReduce.LogSquared.Positions.BlockMeasured
public import GIReduce.LogSquared.Positions.BlockAllLayers

@[expose] public section

/-! # Sum over the child dimensions at the visited grades -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Positions.Mixed.Blocks.Sections

open GI.Position GI.Position.Batches GI.FiniteAlgebra Module

open FrameTree.Levels Module

variable {A V k : Type} [Ring A] [AddCommGroup V] [Module A V]
  [Field k] [Algebra k A] [Module k V] [IsScalarTower k A V]
  [FiniteDimensional k V] [Module.Finite k A]

namespace Ledger

def entries {n : ℕ} (d : Fin n → List ℕ) (j : ℕ) (hj : j ≤ n) : List ℕ :=
  match j with
  | 0 => []
  | i+1 => entries d i (Nat.le_of_succ_le hj) ++ d ⟨i,hj⟩

variable (A V k) {b : ℕ} (d : Fin (finrank k A) → List ℕ)
    (cost : ∀ j, squares (d j) ≤ (b+4) * (gradeDim A V k j.val)^2 ∧
      ∀ m ∈ d j, m ≤ finrank k V)
include cost

omit [FiniteDimensional k V] [Module.Finite k A] in
theorem prefix_bound (j : ℕ) (hj : j ≤ finrank k A) :
    squares (entries d j hj) ≤ (b+4) * (∑ i ∈ Finset.range j, gradeDim A V k i)^2 ∧
    ∀ m ∈ entries d j hj, m ≤ finrank k V := by
  induction j with
  | zero => exact ⟨Nat.zero_le _,fun _ h => (List.not_mem_nil h).elim⟩
  | succ i ih =>
    obtain ⟨ha,hn⟩ := ih (Nat.le_of_succ_le hj)
    obtain ⟨hc,hm⟩ := cost ⟨i,hj⟩
    rw [entries,Finset.sum_range_succ]
    constructor
    · have e := Nat.add_le_add ha hc
      rw [← mul_add] at e
      simp only [squares,List.map_append,List.sum_append] at e ⊢
      exact e.trans (Nat.mul_le_mul_left _ (by rw [add_sq]; omega))
    exact fun m h => (List.mem_append.mp h).elim (hn m) (hm m)

theorem total :
    squares (entries d (finrank k A) le_rfl) ≤ (b+4) * (finrank k V)^2 ∧
    ∀ m ∈ entries d (finrank k A) le_rfl, m ≤ finrank k V := by
  have e := prefix_bound A V k d cost _ le_rfl
  rwa [grade_all] at e

end Ledger

end GI.LogSquared.Positions.Mixed.Blocks.Sections
end
