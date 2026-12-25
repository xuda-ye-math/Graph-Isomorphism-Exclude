module

public import GIMachine.First.Prefix.Entry

@[expose] public section

/-!
# Compiling the Sims prefix procedure onto the bit machine

The cost includes the trace and both serialized values. A table
contains at most the square of the degree many entries, regardless
of the input generator count. The compiler uses registers beginning
at the caller's indicated cutoff.
-/

noncomputable section

namespace GI.RAM.First.Prefix

open Window GraphIso GraphIso.Cost GraphIso.TM GI.Faithful.Window.Closed

variable {N : ℕ} (m : ℕ) (gs : List (Window.Table N))

theorem input_length (hm : m ≤ N) :
    (ser Input (request m gs)).length ≤
      N+1 + (N+1 + (gs.length * (permSize N+1) + 1)) := by
  change (ser .nat m ++ (ser .nat N ++ ser Ty.gens (Compact.rows gs))).length ≤ _
  rw [List.length_append,List.length_append]
  have hg := gens_size (Compact.rows_valid gs)
  rw [Compact.rows_length] at hg
  exact Nat.add_le_add ((nat_size m).trans (Nat.add_le_add_right hm _))
    (Nat.add_le_add (nat_size N) hg)

theorem output_length :
    (ser Ty.gens (Compact.rows (FrameTable.Kernel.prefix m gs))).length ≤
      N*N * (permSize N+1) + 1 := by
  have hg := gens_size (Compact.rows_valid (FrameTable.Kernel.prefix m gs))
  rw [Compact.rows_length] at hg
  exact hg.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _
    (FrameTable.Kernel.prefix_length m gs)) _)

theorem price (n r : ℕ) :
    fee n r + (n+1 + (n+1 + (r*(permSize n+1) + 1))) + (n*n*(permSize n+1) + 1) + 1 ≤
      24 * (16+n+r)^6 := by
  unfold fee permSize Sims.buildCost Sims.initCost Sims.slotCost Sims.insCost
    Sims.itemCost Sims.siftCost
  ring_nf
  omega

theorem trace (hm : m ≤ N) :
    ∃ tr : Trace Signature.empty,
      Runs Ctx.empty.O (base.proc Ty.denote) (entry Ty.denote (request m gs))
        (Compact.rows (FrameTable.Kernel.prefix m gs)) tr ∧
      tr.localCost + (ser Input (request m gs)).length +
        (ser Ty.gens (Compact.rows (FrameTable.Kernel.prefix m gs))).length + 1 ≤
        24 * (16+N+gs.length)^6 := by
  obtain ⟨tr,hr,hk,_⟩ := entry_run m gs
  rw [Trace.cost_empty] at hk
  refine ⟨tr,hr,?_⟩
  exact (Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add hk (input_length m gs hm)) (output_length m gs)) 1).trans (price _ _)

def block (k : ℕ) := Stacks.Compiler.block base entry (Compress.ports k)

def factor (k : ℕ) := Stacks.Compiler.overhead base entry (Compress.ports k) * 24^120

def E : ℕ := 6*120

set_option exponentiation.threshold 1024 in
theorem block_run (hm : m ≤ N) (k : ℕ) (s : State) (hl : low s) (hh : high k s) :
    RunsTo (block k) (s.set 1 (numeral m ++ (numeral N ++ tagged 10 both gs)))
      (s.set 0 (tagged 10 both (FrameTable.Kernel.prefix m gs)))
      (factor k * (16+N+gs.length)^E) := by
  obtain ⟨tr,hr,hk⟩ := trace m gs hm
  have h := Stacks.Compiler.internal_run base entry entry_wf (x := request m gs)
    (v := Compact.rows (FrameTable.Kernel.prefix m gs)) (tr := tr) hr (Compress.ports k)
    (s := s) ⟨hl 1 (by decide),hl 0 (by decide),hh⟩
  rw [request,wire_pair,wire_nat,wire_pair,wire_nat,Compact.rows,wire_gens,
    Compact.rows,wire_gens] at h
  apply h.mono
  have bound := Nat.mul_le_mul_left (Stacks.Compiler.overhead base entry (Compress.ports k))
    (Nat.pow_le_pow_left hk 120)
  rwa [Nat.mul_pow,← pow_mul,← Nat.mul_assoc] at bound

end GI.RAM.First.Prefix
