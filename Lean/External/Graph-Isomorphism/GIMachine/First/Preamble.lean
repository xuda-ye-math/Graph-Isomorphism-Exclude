module

public import GIMachine.First.Matrix.Price
public import GIMachine.First.Layout

@[expose] public section

/-!
# From an encoded graph payload to the exact first-table packet

The bit program has no group-theoretic advice and performs no oracle
calls. It preserves the rest of the machine, including all addresses in
memory. The slot and the start of the private register bank are fixed
before the input is known.
-/

noncomputable section

namespace GI.RAM.First.Actual

open Request

def assemble (k : ℕ) := Program.seq prepare (.seq (matrix k) finish)

variable {p x : ℕ} (k : ℕ)
    (ps : List (Window.Table p × Window.Table x)) (col : Fin x → ℕ)

theorem scale {u v : ℕ} (c t : ℕ) (h : u ≤ v) : c*u^t ≤ c*v^t :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h t)

def charge := total p x ps.length (header ps).length (vector col).length
  (header ps ++ Matrix.bits ps col).length
  (Compiler.actualFee k * volume p x ps.length ^ 480)

theorem assemble_run (s : State) (he : low s) (hf : high k s) :
    RunsTo (assemble k) (s.set 0 (header ps ++ vector col))
      (s.set 0 (header ps ++ Matrix.bits ps col)) (charge k ps col) :=
  (prepare_run ps col s he).seq
    ((matrix_run k ps col s he hf).seq (finish_run ps col s he (Matrix.bits ps col)))

end GI.RAM.First.Actual

namespace GI.Graph.Payload

open RAM.First

variable {d : ℕ} (w : Payload) (h : GammaHat d w.baseGroup) (hf : w.FaithfulFirst)

theorem volume_le_size : volume w.p w.x w.body.1.length ≤ w.size := by
  simp only [volume,size,encode,bodyCodec,Codec.pair,Codec.list,List.length_append,Codec.nat_length]
  omega

theorem preamble_input : w.encode = Request.header w.body.1 ++ Request.vector w.body.2 := by
  simp only [encode,bodyCodec,Codec.pair,Request.header,Request.vector,Codec.list,List.append_assoc]
  rfl

theorem preamble_output :
    ((w.firstTable h hf).packet (w.firstBase h hf)).encode =
      Request.header w.body.1 ++ Matrix.bits w.body.1 w.body.2 := by
  rw [(w.first_wires h hf).2,w.first_matrix_data h hf]
  rfl

set_option exponentiation.threshold 512 in
include h hf in
theorem preamble_charge (k : ℕ) :
    Actual.charge k w.body.1 w.body.2 ≤ (Compiler.actualFee k+3815)*w.size^482 := by
  have hv := w.volume_le_size
  have ht := w.size_inputs
  have hi : (Request.header w.body.1).length + (Request.vector w.body.2).length ≤ w.size := by
    rw [← List.length_append,← w.preamble_input,size]
    omega
  have hz := w.first_size h hf
  rw [Tables.Input.measure,w.preamble_output h hf] at hz
  exact Actual.total_bound (by omega) (by omega) (by omega) (by omega)
    (le_trans (Nat.le_add_left _ _) hz) (by decide : 14 ≤ 480)
    (Actual.scale (Compiler.actualFee k) 480 hv)

end GI.Graph.Payload

namespace GI.RAM.First

open GI.Graph

def preamble (slot k : ℕ) := relocate slot k (Actual.assemble (k+30))

def coefficient (k : ℕ) := (Compiler.actualFee (k+30)+3815)*8^482

set_option exponentiation.threshold 512 in
theorem preamble_run {d : ℕ} (slot k : ℕ) (hs : slot < k) (w : Payload)
    (h : GammaHat d w.baseGroup) (hf : w.FaithfulFirst) (s : State)
    (hw : s.reg slot = w.encode) (he : ∀ i, k ≤ i → s.reg i = []) :
    RunsTo (preamble slot k) s
      (s.set slot ((w.firstTable h hf).packet (w.firstBase h hf)).encode)
      (coefficient k * (w.encode.length+2)^482) := by
  rw [w.preamble_input] at hw
  rw [w.preamble_output h hf]
  refine (relocate_run slot k _ _ _ _ (Actual.assemble_run (k+30) w.body.1 w.body.2)
    s hw he hs).mono ((w.preamble_charge h hf (k+30)).trans ?_)
  rw [coefficient,Nat.mul_assoc,← Nat.mul_pow]
  exact Actual.scale (Compiler.actualFee (k+30)+3815) 482 (by unfold Payload.size; omega)

end GI.RAM.First
