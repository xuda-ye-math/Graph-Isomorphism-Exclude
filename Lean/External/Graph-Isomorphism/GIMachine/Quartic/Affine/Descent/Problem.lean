module

public import GIMachine.Quartic.Affine.Descent.View
public import GIMachine.First.Quartic.Projection.Inflation.Solvable.Reply
public import GIReduce.Bound.Quartic.Inflation.Scale

@[expose] public section

/-!
# Typed affine packets and the two local interfaces

The unary size is the same at every recursive node. A selector returns
a leading bit followed by the ordered rows of a proper cut, or a single
zero bit on a simple module. A simple call returns a shortened coset on
the current permutation cover.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Descent

open GI.Faithful GI.Vector.Affine GI.Quartic.Inflation

structure Problem (i : ℕ) where
  d : ℕ
  hd : 5 ≤ d
  N : ℕ
  p : ℕ
  [prime : Fact p.Prime]
  P : Type
  [finite : Fintype P]
  [equal : DecidableEq P]
  M : GI.Vector.Affine.Frame.{0,0,0} p P d
  m : ℕ
  u : M.G →* Perm m
  view : View M u
  x : Job M
  h : M.Envelope i N

attribute [instance] Problem.prime Problem.finite Problem.equal

structure Positive (i : ℕ) extends Problem i where
  hn : 0 < M.dimension

structure Leaf (i : ℕ) extends Positive i where
  hs : M.action.Simple

variable {i : ℕ} (D : ∀ d, Procedures d i)

namespace Problem

variable (z : Problem i)

def cap := capacity z.d i z.N

def input := Codec.nat.put z.N ++ packet z.u z.x

def output (hf : Inflated.AffineInput z.M i z.N) :=
  Solvable.reply z.u ((D z.d).solver.run z.N z.x hf).1.answer

def rowsOf (C : z.M.Cut) := rows z.M.coords C.rows

def tag : Decision z.M → Bits
  | .inl C => true :: z.rowsOf C
  | .inr _ => [false]

def quotient (C : z.M.Cut) : Positive i where
  d := z.d
  hd := z.hd
  N := z.N
  p := z.p
  P := z.P
  M := C.upper
  m := z.m
  u := z.u
  view := z.view.upper C
  x := z.x.quotient C
  h := z.h.upper C
  hn := C.upper_pos

def residual (C : z.M.Cut) (b : GeneratorCoset z.M.G)
    (hb : b.solutions = (z.x.quotient C).solutions)
    (hl : b.generators.length ≤ Nat.card z.P * Nat.card z.P) : Positive i where
  d := z.d
  hd := z.hd
  N := z.N
  p := z.p
  P := z.P
  M := C.lower.restrict b.generators
  m := z.m
  u := z.u.comp (listGroup b.generators).subtype
  view := z.view.lower C b.generators
  x := z.x.residual C b hb
  h := z.h.lower C b.generators hl
  hn := C.lower_pos

end Problem

namespace Positive

variable (z : Positive i)

def selection := z.tag ((D z.d).select z.M z.h z.hn).1

def execution := (D z.d).run z.x z.h z.hn

def result := Solvable.reply z.u (z.execution D).reply.answer

end Positive

namespace Leaf

variable (z : Leaf i)

def result := Solvable.reply z.u ((D z.d).simple z.x z.h z.hn z.hs).1.answer

end Leaf

end GI.RAM.First.Quartic.Inflation.Affine.Descent
