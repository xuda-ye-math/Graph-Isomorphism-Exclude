module

public import GIMachine.Window.Compact.Price
public import GIMachine.Window.Packet

@[expose] public section

/-!
# Realizing the closed fold on the bit machine

The input is the serialized coset prepared by the input adapter.
The output decoder recovers the original shift because the closed
fold inverts it once before returning the compressed list.
-/

noncomputable section

namespace GI.RAM.Window.Compact

open GI.Faithful Stacks GraphIso GraphIso.Cost

variable {n : ℕ} (ps : List (Table n)) (p : Table n)

theorem input_wire :
    Compiler.wire Input (instanceData ps p) = WindowInput.groupBits ps p := by
  rw [instanceData,wire_pair,wire_perm,wire_pair,wire_nat,wire_pair,rows,wire_gens,
    show Compiler.wire .unit () = [] from rfl,List.append_nil]
  rfl

theorem output_wire :
    Compiler.wire Output (replyData ps p) = Codec.nat.put 9 ++ fields p⁻¹ ps := by
  change Codec.nat.put 9 ++ Compiler.wire Input (instanceData ps p⁻¹) = _
  rw [input_wire]
  rfl

def routine (k : ℕ) := Compiler.block base entry (ports k)

def overhead (k : ℕ) := Compiler.overhead base entry (ports k)

theorem run (k : ℕ) {s : State} (hs : vacant k s) :
    RunsTo (routine k) (s.set 1 (WindowInput.groupBits ps p))
      (s.set 0 (Codec.nat.put 9 ++ fields p⁻¹ (compressGenerators ps)))
      (overhead k * (estimate n ps.length)^120) := by
  obtain ⟨tr,hr,hb⟩ := trace ps p
  have he := Compiler.internal_run base entry entry_wf (x := instanceData ps p)
    (v := replyData (compressGenerators ps) p) (tr := tr) hr (ports k) hs.ports_ready
  rw [input_wire,output_wire] at he
  exact he.mono (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb _))

def localReply (ps : List (Table n)) (p : Table n) :=
  (Payload.cosetCodec n).option.put (some ⟨ps,p⟩)

theorem decode {s : State} (h : s.reg 0 = []) (ho : s.reg 1 = []) (he : ready s) :
    RunsTo readReply (s.set 0 (Codec.nat.put 9 ++ fields p⁻¹ (compressGenerators ps)))
      (s.set 1 (localReply (compressGenerators ps) p)) (1200*(n+1)^5) := by
  have hr := readReply_some p⁻¹ (compressGenerators ps)
    (s.set 0 (Codec.nat.put 9 ++ fields p⁻¹ (compressGenerators ps))) []
    (by simp) he
  rw [State.set_set,State.set_eq _ h,State.set_other _ (show 1 ≠ 0 by decide),
    ho,List.append_nil,packet,inv_inv] at hr
  have hh : n*n ≤ 2*n*(2*n) := Nat.mul_le_mul (by omega) (by omega)
  exact hr.mono (conversion_bound _ ((short_count ps).trans hh))

def core (k : ℕ) := Program.seq (routine k) readReply

theorem core_run (k : ℕ) {s : State} (hs : vacant k s) :
    RunsTo (core k) (s.set 1 (WindowInput.groupBits ps p))
      (s.set 1 (localReply (compressGenerators ps) p))
      (1 + overhead k * (estimate n ps.length)^120 + 1200*(n+1)^5) :=
  (run ps p k hs).seq (decode ps p (hs 0 (.inl (by decide))) (hs 1 (.inl (by decide)))
    hs.decode_ready)

end GI.RAM.Window.Compact
