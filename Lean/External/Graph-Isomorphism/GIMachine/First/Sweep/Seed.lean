module

public import GIMachine.First.Layout
public import GIReduce.Table.Encoding

@[expose] public section

/-!
# Initial accumulator on the faithful coordinates
-/

namespace GI.RAM.First.Sweep

open GI.Faithful

structure Seed where
  program : ℕ → Program
  A : ℕ → ℕ
  b : ℕ
  run : ∀ k {p x : ℕ} (ps : List (Window.Table p × Window.Table x))
      (cells : Tables.Matrix p x) (s : State), low s → high k s →
    let bits := (Tables.Packet.mk p x (ps,cells)).encode
    let start : GeneratorCoset (Window.Table p) := ⟨compressGenerators (ps.map Prod.fst),1⟩
    RunsTo (program k) (s.set 0 bits) (s.set 0 ((Payload.cosetCodec p).option.put (some start)))
      (A k * (bits.length+2)^b)

end GI.RAM.First.Sweep
