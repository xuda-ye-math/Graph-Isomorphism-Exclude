module

public import GIMachine.First.Quartic.Lower.Control
public import GIMachine.Graph.Rooted.Formula.Basic

@[expose] public section

/-!
# Controller for a list of orbit-layer jobs

A job is either an unavailable alignment or a pair of input words.
The two payloads are individually framed. A false bit ends the queue.
The original layer and all replies so far follow that delimiter.
-/

namespace GI.Quartic.Table.Lower.Segments

open GI.RAM GI.RAM.Formula GI.RAM.First.Affine

abbrev Item := Option (Bits × Bits)

structure Task (Q : Type) where
  item : Item
  reply : Bits
  log : List Q
  fee : ℕ

def item : Item → Bits
  | none => [true,false]
  | some (u,v) => true :: true :: (Driver.frame u ++ Driver.frame v)

def state (x : Bits) (l : List Item) (y : Bits) :=
  l.flatMap item ++ (false :: (Driver.frame x ++ y))

def slot (deg : ℕ) := 44+deg

def mark := Program.seq (.op (.push 0 true))
  (.seq (.op (.push 0 false)) (.op (.push 0 true)))

def move (i : ℕ) := Program.seq (transfer i 2) (transfer 2 0)

def missing := Program.seq (transfer 0 1)
  (.seq (.op (.push 0 false)) (.seq (transfer 1 0) mark))

def save (deg : ℕ) := Program.seq mark
  (.seq (Driver.save 0 (Control.stack deg) 2) (.op (.pop (Control.stack deg))))

def load (deg : ℕ) := Program.seq (Driver.restore 1 0 2)
  (.seq (Driver.restore (slot deg) 0 2) (.seq (save deg) (move 1)))

def beginJob (deg : ℕ) (I : Block) :=
  Block.seq (.basic (load deg)) (.seq I (.basic (move (slot deg))))

def codeLow (_deg : ℕ) (start : Program) := Block.basic start

def codeNext (deg : ℕ) (I : Block) (finish : Program) :=
  Control.split (Control.split (beginJob deg I) (.basic missing)) (.basic finish)

def stepCost (N : ℕ) := 1000 * (N+1)

def overhead (N : ℕ) := 9 + N + (N * stepCost N + (12 + N))

theorem overhead_poly : Poly overhead :=
  ((Poly.const 9).add Poly.input).add
    ((Poly.input.mul ((Poly.const 1000).mul (Poly.input.add (Poly.const 1)))).add
      ((Poly.const 12).add Poly.input))

end GI.Quartic.Table.Lower.Segments
