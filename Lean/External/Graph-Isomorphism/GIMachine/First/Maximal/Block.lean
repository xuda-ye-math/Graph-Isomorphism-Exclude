module

public import GIMachine.First.Maximal.Solver
public import GIMachine.First.Least.Block

@[expose] public section

/-!
# Compiling the maximal block search

Numbering a primitive action can give one class per point. The
output bound includes the extra bit for that full count.
-/

noncomputable section

namespace GI.RAM.First.Maximal

open Window GraphIso GraphIso.Cost GraphIso.TM GI.Faithful.Window.Closed

variable {G : Type} [Group G] {n : ℕ} (ρ : RightAction G (Fin n))
    (gs : List G) (r : Setoid (Fin n)) [DecidableRel r.r]
    (he : ∀ x y, (x,y) ∈ GI.Blocks.search ρ (List.finRange n) gs ↔ r x y)

theorem output_size : (ser Least.Output (output r)).length ≤ n+1 + (n*(n+1)+1) := by
  change (ser .nat (Tables.BlockIndex.count r) ++ ser (.array .nat) (Array.ofFn (parent r))).length ≤ _
  rw [List.length_append]
  refine Nat.add_le_add ((nat_size _).trans (Nat.succ_le_succ (count_le r)))
    (row_size _ (Array.size_ofFn ..) ?_)
  intro i hi
  let j : Fin n := ⟨i,hi⟩
  exact lt_of_eq_of_lt (get_ofFn (parent r) j) (parent_lt r j)

theorem extra (n m : ℕ) : Compact.width n m + (n+1+(n*(n+1)+1)) + 1 ≤
    Least.size n m ^ 12 := by
  apply le_trans _ (Nat.pow_le_pow_right (by unfold Least.size; omega) (by decide : 3 ≤ 12))
  unfold Least.size Compact.width permSize
  ring_nf
  omega

include he in
theorem trace :
    ∃ tr : Trace Signature.empty,
      Runs Ctx.empty.O (base.proc Ty.denote) (entry Ty.denote (Least.input ρ gs))
        (output r) tr ∧
      tr.localCost + (ser Least.Input (Least.input ρ gs)).length +
        (ser Least.Output (output r)).length + 1 ≤ 2 * Least.size n gs.length ^ 12 := by
  obtain ⟨tr,hr,hk,_⟩ := entry_run ρ gs r he
  rw [Trace.cost_empty] at hk
  have hl := hk.trans (bill_bound _ _)
  have h₁ := Least.input_size ρ gs
  have h₂ := output_size r
  have h₃ := extra n gs.length
  exact ⟨tr,hr,by omega⟩

def block (k : ℕ) := Stacks.Compiler.block base entry (Compress.ports k)

def factor (k : ℕ) := Stacks.Compiler.overhead base entry (Compress.ports k) * 2^120

def E : ℕ := 12*120

theorem output_wire :
    Stacks.Compiler.wire Least.Output (output r) =
      numeral (Tables.BlockIndex.count r) ++ row (List.ofFn (parent r)) := by
  rw [output,wire_pair,wire_nat,wire_array,Array.toList_ofFn]

include he in
theorem block_run (k : ℕ) (s : State) (hl : low s) (hh : high k s) :
    RunsTo (block k) (s.set 1 (numeral n ++ tagged 10 both (gs.map ρ.toPerm)))
      (s.set 0 (numeral (Tables.BlockIndex.count r) ++ row (List.ofFn (parent r))))
      (factor k * Least.size n gs.length ^ E) := by
  obtain ⟨tr,hr,hk⟩ := trace ρ gs r he
  have h := Stacks.Compiler.internal_run base entry entry_wf (x := Least.input ρ gs)
    (v := output r) (tr := tr) hr (Compress.ports k) (s := s)
    ⟨hl 1 (by decide),hl 0 (by decide),hh⟩
  rw [Least.input_wire,output_wire] at h
  have bound := Nat.mul_le_mul_left (Stacks.Compiler.overhead base entry (Compress.ports k))
    (Nat.pow_le_pow_left hk 120)
  rw [Nat.mul_pow,← pow_mul,← Nat.mul_assoc,← E,← factor] at bound
  exact h.mono bound

end GI.RAM.First.Maximal
