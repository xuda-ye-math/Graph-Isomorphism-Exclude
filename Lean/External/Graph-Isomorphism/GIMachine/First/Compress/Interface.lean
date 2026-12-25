module

public import GIMachine.First.Request.Prepare
public import GIMachine.Window.Compact.Program

@[expose] public section

/-!
# Input and output of the cover compression program

The number of generators of the cover and of each coset is unrestricted
on input. The output inserts an empty denominator and compresses all
three generator lists while retaining the two representatives.
-/

noncomputable section

namespace GI.RAM.First.Compress

open GI.Faithful

variable {n : ℕ} (gs : List (Window.Table n)) (a b : GeneratorCoset (Window.Table n))

def raw :=
  Codec.nat.put n ++ ((Codec.permutation n).list.put gs ++
    ((Payload.cosetCodec n).put a ++ (Payload.cosetCodec n).put b))

def target :=
  Payload.encode ⟨n,compressGenerators gs,[],⟨compressGenerators a.generators,a.rep⟩,
    ⟨compressGenerators b.generators,b.rep⟩⟩

def volume := 16+n+gs.length+a.generators.length+b.generators.length

structure Routine where
  program : ℕ → Program
  A : ℕ → ℕ
  E : ℕ
  run : ∀ (k : ℕ) {n : ℕ} (gs : List (Window.Table n)) (a b : GeneratorCoset (Window.Table n))
    (s : State), low s → high k s →
    RunsTo (program k) (s.set 0 (raw gs a b)) (s.set 0 (target gs a b)) (A k * volume gs a b ^ E)

end GI.RAM.First.Compress
