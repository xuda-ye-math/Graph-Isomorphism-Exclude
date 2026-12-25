module

public import Isomorphism.LogSquared.FrameRAM.CoreZero
public import GIReduce.LogSquared.Positions.TreeBatches

@[expose] public section

/-! # Locate a balanced pivot in the displayed order of the active sites -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Support
open FrameTree
variable {I : Type} [DecidableEq I] (u : I → ℕ)

def before (l : List I) (j : Fin l.length) :=
  ∑ i : Fin l.length, if i.val < j.val then u (l.get i) else 0

theorem pivot_mem (l : List I) (h : l.Nodup) (M : ℕ) (j : Fin l.length) :
    l.get j ∈ seed u l M ↔ 2 * before u l j < M := by
  induction l generalizing M with
  | nil => exact Fin.elim0 j
  | cons x l ih =>
    by_cases hz : M = 0
    · simp [hz,seed]
    rw [seed,ite_eq_right hz]
    cases j using Fin.cases with
    | zero =>
      simp only [before,Fin.val_zero,Nat.not_lt_zero,ite_false,Finset.sum_const_zero,
        mul_zero,List.get_cons_zero,Finset.mem_insert_self,true_iff]
      exact Nat.pos_of_ne_zero hz
    | succ j =>
      have e : before u (x::l) j.succ = u x + before u l j := by
        simp only [before,List.length_cons,Fin.sum_univ_succ,Fin.val_zero,Fin.val_succ,
          Nat.zero_lt_succ,ite_true,List.get_cons_zero,Nat.succ_lt_succ_iff]
        rfl
      obtain ⟨hx,hl⟩ := List.nodup_cons.mp h
      have ne : l.get j ≠ x := fun t => hx (t ▸ List.get_mem l j)
      rw [e,Finset.mem_insert]
      change l.get j = x ∨ l.get j ∈ seed u l (M - 2*u x) ↔ _
      rw [or_iff_right ne,ih hl]
      omega

end Support

end GI.LogSquared.FrameRAM
end
