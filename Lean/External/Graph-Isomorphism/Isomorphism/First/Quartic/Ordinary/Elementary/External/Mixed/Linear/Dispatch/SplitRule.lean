module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Linear.Dispatch.Code

@[expose] public section

/-!
# Two resumptions in a subspace split

The first child solves the intersection. On success its representative
is saved while the quotient child is running. After the second return
we shift to the ambient coset and solve the residual affine problem.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LinearRAM.Flow.Split

open Solvable
open Solvable.Control (tag done narrowHeader accepts prepend short result gather)

open Derivation Formula Image GI.FiniteAlgebra.Transport
open GI.FiniteAlgebra.Dispatch (Result)
open GI.RAM.Quartic.Aligned.Common
open Solvable.Control (runs_of_range leave)

def next (X : Job) (C : X.N.Cut) (header : Bits)
    (u : Option (GeneratorCoset X.N.G)) :=
  match u with
  | none => done [false]
  | some b => join X C b.rep (header ++ (X.second C b).packet)

def close (X : Job) (C : X.N.Cut) (u : Option (GeneratorCoset X.N.G))
    (ok : answers u = X.request.endpoints C) : Option (GeneratorCoset X.N.G) :=
  match u with
  | none => none
  | some v => X.finish C v ok

structure Intersection where
  X : Job
  C : X.N.Cut
  j : ℕ
  header : Bits
  u : Option (GeneratorCoset X.N.G)
  out : Bits

namespace Intersection

variable (t : Intersection)

def input := divide t.X t.C t.j t.header
def child := tag t.j (t.X.lower t.C).packet
def link : Link := ⟨t.child,reply t.X.act t.u,next t.X t.C t.header t.u⟩
def rule : Rule := ⟨t.input,t.out,some t.link⟩

end Intersection

structure Second where
  X : Job
  C : X.N.Cut
  b : GeneratorCoset X.N.G
  high : Bits
  z : Option (GeneratorCoset (listGroup b.generators))
  ok : answers (Result.shift (listGroup b.generators).subtype b.rep z) = X.request.endpoints C

namespace Second

variable (t : Second)

def input := restore t.X t.C t.b.rep t.high
def shifted := Result.shift (listGroup t.b.generators).subtype t.b.rep t.z
def answer := close t.X t.C t.shifted t.ok
def output := result t.X.toFrame t.answer
def response := reply (t.X.toFrame.restrict t.b.generators).act t.z
def link : Link := ⟨t.high,t.response,done t.output⟩
def rule : Rule := ⟨t.input,t.output,some t.link⟩

end Second

def acceptDivide := accepts Intersection.rule
def accept := accepts Second.rule

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LinearRAM.Flow.Split
