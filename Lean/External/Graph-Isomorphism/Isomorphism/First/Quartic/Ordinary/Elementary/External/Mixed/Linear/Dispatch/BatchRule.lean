module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Linear.Dispatch.Code

@[expose] public section

/-!
# A batch of subgroup calls in transversal order

The cursor counts completed jobs. Before the end it issues exactly
one child request and stores a continuation for the longer prefix.
At the end the branch returns the compressed ambient merge.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LinearRAM.Flow.Batch

open Solvable
open Solvable.Control (tag done narrowHeader accepts prepend short result gather)

open Derivation

def rule (X : Job) (s ws : List X.N.G) (header : Bits)
    (z : X.N.G → Option (GeneratorCoset (listGroup s))) (i : ℕ) : Rule :=
  ⟨batch X s ws header z i, gather X.toFrame s ws z,
    if h : i < ws.length then
      let w := ws.get ⟨i,h⟩
      some ⟨header ++ (X.restrict s w).packet, reply (X.toFrame.restrict s).act (z w),
        scan X s ws header z (i+1)⟩
    else none⟩

structure Task where
  X : Job
  s : List X.N.G
  ws : List X.N.G
  header : Bits
  z : X.N.G → Option (GeneratorCoset (listGroup s))
  i : ℕ

def Task.rule (t : Task) := Batch.rule t.X t.s t.ws t.header t.z t.i

def accept := accepts Task.rule

theorem mem (X : Job) (s ws : List X.N.G) (header : Bits)
    (z : X.N.G → Option (GeneratorCoset (listGroup s))) (i : ℕ) :
    accept (rule X s ws header z i) :=
  ⟨⟨X,s,ws,header,z,i⟩,rfl⟩

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LinearRAM.Flow.Batch


