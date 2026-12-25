module

public import GIReduce.LogSquared.Positions.BlockPass

@[expose] public section

/-!
# A prefix pays only for the radical layers crossed so far
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Blocks
namespace Sections
open Module
variable {A Z : Type} [Ring A] [AddCommGroup Z] [Module A Z]
    {C B X Y : Submodule A Z}

variable {k G : Type} [Field k] [Group G] [Module k Z]

namespace Cover
variable (U : Cover A k G Z) [Algebra k A] [IsScalarTower k A Z]

variable (x y : Z)
open GI.FiniteAlgebra.Transport

open Coupling FrameTree.Levels
variable [FiniteDimensional k Z]

namespace Factory
variable {U x y} {b : ℕ} (D : U.Factory x y b) (f : ∀ q, D.Answer q)
variable [Finite G]

def spent (j : ℕ) (hj : j ≤ finrank k A) := ((D.sweep j hj).requests f).map D.dim

theorem spent_next {j : ℕ} (hj : j+1 ≤ finrank k A) :
    D.spent f (j+1) hj = D.spent f j (Nat.le_of_succ_le hj) ++
      ((D.extend hj ((D.sweep j (Nat.le_of_succ_le hj)).run f)).requests f).map D.dim := by
  rw [spent,sweep,Query.requests_bind,List.map_append]
  rfl

theorem prefix_price (j : ℕ) (hj : j ≤ finrank k A) :
    squares (D.spent f j hj) ≤ (b+4)*(∑ i ∈ Finset.range j, gradeDim A Z k i)^2 ∧
      ∀ n ∈ D.spent f j hj, n ≤ finrank k Z := by
  induction j with
  | zero => exact ⟨Nat.zero_le _,fun n h => False.elim (List.not_mem_nil h)⟩
  | succ j ih =>
    obtain ⟨ha,hn⟩ := ih (Nat.le_of_succ_le hj)
    obtain ⟨hc,hm⟩ := D.extend_price f hj ((D.sweep j (Nat.le_of_succ_le hj)).run f)
    rw [D.spent_next, Finset.sum_range_succ]
    constructor
    · have he := Nat.add_le_add ha hc
      rw [← mul_add] at he
      simp only [squares,List.map_append,List.sum_append] at he ⊢
      exact he.trans (Nat.mul_le_mul_left _ (by
        rw [add_sq]; omega))
    · intro n h
      exact (List.mem_append.mp h).elim (hn n) (hm n)

theorem prefix_silent {j m : ℕ} (h : j ≤ m) (hm : m ≤ finrank k A)
    (he : ((D.sweep j (h.trans hm)).run f).answer = none) :
    D.spent f m hm = D.spent f j (h.trans hm) ∧ ((D.sweep m hm).run f).answer = none := by
  induction h with
  | refl => exact ⟨rfl,he⟩
  | @step i h ih =>
    obtain ⟨ha,hn⟩ := ih (Nat.le_of_succ_le hm) he
    obtain ⟨hs,ht⟩ := D.silent f hm _ hn
    rw [spent_next,ha,hs,List.map_nil,List.append_nil,sweep,Query.run_bind]
    exact ⟨rfl,ht⟩

end Factory

end Cover

end Sections

end Blocks

end Mixed
end GI.LogSquared.Positions
end

