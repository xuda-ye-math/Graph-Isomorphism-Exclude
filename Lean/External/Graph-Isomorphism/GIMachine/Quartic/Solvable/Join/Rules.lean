module

public import GIMachine.First.Quartic.Projection.Inflation.Solvable.Control.Code

@[expose] public section

/-!
# Local rules for an affine split

A quotient success supplies the representative needed after the
residual computation. Its absence sends the failure tag directly to
the final command. Only one child and one resumption are exposed by
each of these two rules.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Solvable.Control.Join

open Derivation Formula Image GI.FiniteAlgebra.Transport

def link (F : Frame) (b : GeneratorCoset F.N.G) (low : Bits)
    (z : Option (GeneratorCoset (listGroup b.generators))) : Rule :=
  ⟨restore F b.rep low,shifted F b z,
    some ⟨low,reply (F.restrict b.generators).act z,done (shifted F b z)⟩⟩

def continuation (X : Job) (C : X.N.Cut) (j : ℕ)
    (u : Option (GeneratorCoset X.N.G)) (hu : answers u = (X.x.onQuotient C).solutions) : Bits :=
  match u with
  | none => done [false]
  | some b =>
    have hb : b.solutions = (X.x.onQuotient C).solutions := hu
    join X.toFrame b.rep (tag j (X.residual C b hb).packet)

def divideRule (X : Job) (C : X.N.Cut) (j : ℕ) (high : Bits)
    (u : Option (GeneratorCoset X.N.G)) (hu : answers u = (X.x.onQuotient C).solutions)
    (out : Bits) : Rule :=
  ⟨divide X C j high,out,some ⟨high,reply X.act u,continuation X C j u hu⟩⟩

structure Return where
  F : Frame
  b : GeneratorCoset F.N.G
  low : Bits
  z : Option (GeneratorCoset (listGroup b.generators))

structure Division where
  X : Job
  C : X.N.Cut
  j : ℕ
  high : Bits
  u : Option (GeneratorCoset X.N.G)
  hu : answers u = (X.x.onQuotient C).solutions
  out : Bits

def accept := accepts (fun a : Return => link a.F a.b a.low a.z)

def acceptDivide := accepts (fun a : Division => divideRule a.X a.C a.j a.high a.u a.hu a.out)

theorem accepted (F : Frame) (b : GeneratorCoset F.N.G) (low : Bits)
    (z : Option (GeneratorCoset (listGroup b.generators))) :
    accept (link F b low z) :=
  ⟨⟨F,b,low,z⟩,rfl⟩

theorem acceptedDivide (X : Job) (C : X.N.Cut) (j : ℕ) (high : Bits)
    (u : Option (GeneratorCoset X.N.G)) (hu : answers u = (X.x.onQuotient C).solutions)
    (out : Bits) : acceptDivide (divideRule X C j high u hu out) :=
  ⟨⟨X,C,j,high,u,hu,out⟩,rfl⟩

end GI.RAM.First.Quartic.Inflation.Solvable.Control.Join
