module

public import GIMachine.Quartic.Solvable.Derivation.Interface
public import GIMachine.Quartic.Solvable.Cut.Encoding
public import GIMachine.Quartic.Solvable.Family.Packet
public import GIMachine.Quartic.Solvable.Branch.Result

@[expose] public section

/-!
# The eight commands of the solvable transport stack

Each dispatch tag is followed by a payload. An upper split stores
the prepared quotient request and the original problem. A lower
split stores the lifted representative for the final shift. The
batch command retains a prefix of the requested child replies.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Solvable.Control

open Derivation

def tag (i : ℕ) (w : Bits) := Codec.nat.put i ++ w

def done (w : Bits) := tag 0 w

def main (X : Job) := tag 1 X.packet

def abelian (X : Job) := tag 2 X.packet

def narrowHeader (F : Frame) (k : ℕ) (B : F.N.Family k) :=
  tag 3 (Codec.nat.put k ++ Driver.frame (Family.packet F B))

def narrow (X : Job) (k : ℕ) (B : X.N.Family k) := narrowHeader X.toFrame k B ++ X.packet

def scalar (X : Job) := tag 4 X.packet

def divide (X : Job) (C : X.N.Cut) (j : ℕ) (high : Bits) :=
  Driver.frame high ++ (Codec.nat.put j ++ (Driver.frame X.packet ++ X.rows C.rows))

def split (X : Job) (C : X.N.Cut) (j : ℕ) (high : Bits) := tag 5 (divide X C j high)

def restore (F : Frame) (w : F.N.G) (low : Bits) :=
  Driver.frame low ++ (Codec.nat.put F.n ++ (Codec.permutation F.n).put (F.act w))

def join (F : Frame) (w : F.N.G) (low : Bits) := tag 6 (restore F w low)

def batch (X : Job) (s ws : List X.N.G) (header : Bits)
    (z : X.N.G → Option (GeneratorCoset (listGroup s))) (i : ℕ) :=
  Driver.frame X.packet ++ (Driver.frame (X.groupWord s) ++ (Driver.frame (X.groupWord ws) ++
    (Driver.frame header ++ (Codec.nat.put i ++ Branch.batch X.toFrame s (ws.take i) z))))

def scan (X : Job) (s ws : List X.N.G) (header : Bits)
    (z : X.N.G → Option (GeneratorCoset (listGroup s))) (i : ℕ) :=
  tag 7 (batch X s ws header z i)

def short (F : Frame) (z : Option (GeneratorCoset F.N.G)) :=
  z.map fun b => (⟨F.view.D.reduce b.generators,b.rep⟩ : GeneratorCoset F.N.G)

def result (F : Frame) (z : Option (GeneratorCoset F.N.G)) := reply F.act (short F z)

def gather (F : Frame) (s ws : List F.N.G) (z : F.N.G → Option (GeneratorCoset (listGroup s))) :=
  result F (GeneratorCoset.merge (ws.map (Branch.lifted F s z)))

def shifted (F : Frame) (b : GeneratorCoset F.N.G)
    (z : Option (GeneratorCoset (listGroup b.generators))) :=
  result F (GI.FiniteAlgebra.Dispatch.Result.shift (listGroup b.generators).subtype b.rep z)

def prepend (i : ℕ) (r : Rule) : Rule := {r with input := tag i r.input}

def accepts {T : Type 1} (f : T → Rule) : Rule → Prop := fun r => r ∈ Set.range f

end GI.RAM.First.Quartic.Inflation.Solvable.Control
