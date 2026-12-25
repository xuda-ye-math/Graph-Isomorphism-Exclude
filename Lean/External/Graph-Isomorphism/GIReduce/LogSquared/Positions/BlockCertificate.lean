module

public import GIReduce.LogSquared.Positions.BlockRun

@[expose] public section

/-!
# From radical layer records to the two local inequalities used by the frame tree
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Blocks
open Discrepancy Module FrameTree.Levels

inductive Recorded (m w : ℕ) (children : List ℕ) : Prop
  | direct (empty : children = [])
  | layers {F E : Type} [Field F] [Group E] {N : Subgroup E} [N.Normal]
      {A V k : Type} [Ring A] [AddCommGroup V] [Module A V]
      [Field k] [Algebra k A] [Module k V] [IsScalarTower k A V] [FiniteDimensional k V]
      {n : ℕ} (d : Fin n → Grade F N)
      (periods : ∀ L : Subgroup E, Periods (L ⧸ N.subgroupOf L) (2^w))
      (space : finrank k V ≤ m)
      (dims : ∀ j, (d j).dim = gradeDim A V k j.val)
      (fits : ∀ j, (d j).Fits m)
      (used : children.Sublist ((List.ofFn d).flatMap Grade.budget))

theorem recorded_price {m w : ℕ} {children : List ℕ} (r : Recorded m w children) :
    squares children ≤ 5*m^2*2^w ∧ ∀ n ∈ children, n ≤ m := by
  cases r with
  | direct he => subst children; exact ⟨Nat.zero_le _,by simp⟩
  | layers d hb hm hd hf he =>
    have hl := (prefix_mass _ _ _ d hd).trans hm
    have hall : ∀ a ∈ List.ofFn d, a.Fits m := by
      intro a ha
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
      exact hf i
    obtain ⟨hs,hn⟩ := all_grades hb (List.ofFn d) hall hl
    refine ⟨((he.map _).sum_le_sum (fun _ _ => Nat.zero_le _)).trans (hs.trans ?_),
      fun n h => hn n (he.subset h)⟩
    have hp : 1 ≤ 2^w := Nat.one_le_two_pow
    calc
      _ ≤ (5*2^w)*m^2 := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring

end Blocks

end Mixed
end GI.LogSquared.Positions
end

