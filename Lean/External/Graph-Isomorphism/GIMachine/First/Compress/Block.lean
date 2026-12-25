module

public import GIMachine.First.Compress.Price

@[expose] public section

/-!
# Compiling the three scans on the bit machine

The original unary degree stays in register 17 while the compiled
program runs. This preserves the degree even for an empty list.
-/

noncomputable section

namespace GI.RAM.First.Compress

open Window GraphIso GraphIso.Cost

variable {n : ℕ} (gs : List (Window.Table n)) (a b : GeneratorCoset (Window.Table n))

def source := WindowInput.groupBits b.generators b.rep ++
  (WindowInput.groupBits a.generators a.rep ++ tagged 10 both gs)

def reply (z : GeneratorCoset (Window.Table n)) :=
  Codec.nat.put 9 ++ Window.fields z.rep⁻¹ (compressGenerators z.generators)

def result := reply b ++ (reply a ++ tagged 10 both (compressGenerators gs))

theorem source_eq : Stacks.Compiler.wire Input (request gs a b) = source gs a b := by
  rw [request,wire_pair,Compact.input_wire,wire_pair,Compact.input_wire,Compact.rows,wire_gens]
  rfl

theorem result_eq : Stacks.Compiler.wire Output (response gs a b) = result gs a b := by
  rw [response,wire_pair,wire_pair,Compact.output_wire,Compact.output_wire,Compact.rows,wire_gens]
  rfl

def ports (k : ℕ) : Stacks.Ports := ⟨1,0,30+k,by decide,by omega,by omega⟩

def block (k : ℕ) := Stacks.Compiler.block base entry (ports k)

def factor (k : ℕ) := Stacks.Compiler.overhead base entry (ports k) * 909^120

def E : ℕ := 8*120

def keep (s : State) (n : ℕ) := s.set 17 (ones n)

theorem ports_ready (k : ℕ) (s : State) (hl : low s) (hh : high k s) :
    (ports k).ready (keep s n) := by
  refine ⟨hl 1 (by decide),hl 0 (by decide),?_⟩
  intro i hi
  change 30+k ≤ i at hi
  exact (State.set_other _ (by omega : i ≠ 17) _).trans (hh i hi)

set_option exponentiation.threshold 1024 in
theorem block_run (k : ℕ) (s : State) (hl : low s) (hh : high k s) :
    RunsTo (block k) ((keep s n).set 1 (source gs a b))
      ((keep s n).set 0 (result gs a b)) (factor k * volume gs a b ^ E) := by
  obtain ⟨tr,hr,hk⟩ := trace gs a b
  have h := Stacks.Compiler.internal_run base entry entry_wf (x := request gs a b)
    (v := response gs a b) (tr := tr) hr (ports k) (ports_ready (n := n) k s hl hh)
  rw [source_eq,result_eq] at h
  apply h.mono
  have bound := Nat.mul_le_mul_left (Stacks.Compiler.overhead base entry (ports k))
    (Nat.pow_le_pow_left hk 120)
  rwa [Nat.mul_pow,← pow_mul,← Nat.mul_assoc] at bound

end GI.RAM.First.Compress
