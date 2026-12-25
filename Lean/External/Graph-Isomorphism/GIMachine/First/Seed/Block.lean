module

public import GIMachine.First.Seed.Procedure
public import GIMachine.First.Compiler.Block

@[expose] public section

/-!
# One solver block for the first-column accumulator

The compiled block consumes the header serialization in register 27.
The result on register zero is the same wire as an optional coset
with the identity representative.
-/

noncomputable section

namespace GI.RAM.First.Seed

open Window GraphIso GraphIso.Cost GraphIso.TM GI.Faithful.Window.Closed

def ports (k : ℕ) : Stacks.Ports := ⟨27,0,30+k,by decide,by omega,by omega⟩
def block (k : ℕ) := Stacks.Compiler.block base entry (ports k)
def factor (k : ℕ) := Stacks.Compiler.overhead base entry (ports k) * 500^120
def exponent : ℕ := 8*120

def inputSize (p x m : ℕ) := p+1+(x+1+(m*(permSize p+permSize x+1)+1))

theorem aggregate (p x m n : ℕ) (hp : p ≤ n) (hx : x ≤ n) (hm : m ≤ n) :
    Compact.estimate p m + 4*m + 2*p + 16 + inputSize p x m ≤ 500*(n+2)^8 := by
  have h : Compact.estimate p m + 4*m + 2*p + 16 + inputSize p x m ≤
      Compact.estimate n n + 4*n + 2*n + 16 + inputSize n n n := by
    unfold Compact.estimate inputSize permSize
    gcongr
  apply h.trans
  unfold Compact.estimate inputSize permSize
  ring_nf
  omega

variable {p x : ℕ} (ps : List (Window.Table p × Window.Table x))

theorem input_wire : Stacks.Compiler.wire Input (request ps) = Request.args ps := by
  rw [request,wire_pair,wire_nat,wire_pair,wire_nat,Compiler.columns_wire]
  rfl

theorem request_length : (ser Input (request ps)).length ≤ inputSize p x ps.length := by
  change (ser .nat p ++ (ser .nat x ++ ser Columns (columns ps))).length ≤ _
  rw [List.length_append,List.length_append]
  exact Nat.add_le_add (nat_size p) (Nat.add_le_add (nat_size x) (Compiler.columns_size ps))

theorem trace (n : ℕ) (hp : p ≤ n) (hx : x ≤ n) (hm : ps.length ≤ n) :
    ∃ tr : Trace Signature.empty,
      Runs Ctx.empty.O (base.proc Ty.denote) (entry Ty.denote (request ps)) (result ps) tr ∧
      tr.localCost + (ser Input (request ps)).length +
        (ser Compact.Output (result ps)).length + 1 ≤ 500*(n+2)^8 := by
  obtain ⟨tr,hr,hk,_⟩ := entry_run ps
  rw [Trace.cost_empty] at hk
  refine ⟨tr,hr,le_trans ?_ (aggregate _ _ _ n hp hx hm)⟩
  have ho := Compact.output_length (ps.map Prod.fst) (1 : Window.Table p)
  rw [List.length_map] at ho
  have ht := Compact.total_le p ps.length
  have hi := request_length ps
  unfold result
  omega

set_option exponentiation.threshold 1024 in
theorem block_run (k n : ℕ) (hp : p ≤ n) (hx : x ≤ n) (hm : ps.length ≤ n)
    (s : State) (hl : low s) (hh : high k s) :
    RunsTo (block k) (s.set 27 (Request.args ps))
      (s.set 0 (Codec.nat.put 9 ++
        Window.fields (1 : Window.Table p)⁻¹ (compressGenerators (ps.map Prod.fst))))
      (factor k*(n+2)^exponent) := by
  obtain ⟨tr,hr,hk⟩ := trace ps n hp hx hm
  have h := Stacks.Compiler.internal_run base entry entry_wf (x := request ps)
    (v := result ps) (tr := tr) hr (ports k) (s := s) ⟨hl 27 (by decide),hl 0 (by decide),hh⟩
  rw [input_wire,result,Compact.output_wire] at h
  apply h.mono
  have hb := Nat.mul_le_mul_left (Stacks.Compiler.overhead base entry (ports k))
    (Nat.pow_le_pow_left hk 120)
  rwa [Nat.mul_pow,← pow_mul,← Nat.mul_assoc] at hb

end GI.RAM.First.Seed
