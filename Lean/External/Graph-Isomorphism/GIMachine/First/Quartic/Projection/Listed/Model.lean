module

public import GIReduce.Bound.Small.Local
public import GIMachine.Driver.Stack
public import GIMachine.Graph.Rooted.Formula.Basic

@[expose] public section

/-!
# Wire format for a listed equality test

The numbered source action is used for all cosets and membership
tests. The second domain supplies the anchors of the wreath quotient.
The traversal sees a pair of source elements until its final projection.
-/

namespace GI.RAM.QuarticProjection.Listed

open GI.Position GI.Position.Batches

structure Model where
  S : Type
  H : Type
  Y : Type
  source : Group S
  base : Group H
  eqS : DecidableEq S
  eqY : DecidableEq Y
  finite : Fintype Y
  q : ℕ
  n : ℕ
  w : S →* Wreath H (Fin q)
  u : S →* Equiv.Perm (Fin n)
  inj : Function.Injective u
  R : Domain w Y

attribute [instance] Model.source Model.base Model.eqS Model.eqY Model.finite

def mask {q : ℕ} (I : Finset (Fin q)) := List.ofFn fun i => decide (i ∈ I)

namespace Model

variable (M : Model)

abbrev Pair := GeneratorCoset (M.S × M.S)
abbrev SetOfSlots := Finset (Fin M.q)
abbrev action := Wreath.square M.u

def coset (p : M.Pair) :=
  (Faithful.Payload.cosetCodec (M.n+M.n)).put (p.project M.action)

def answer (a : Option M.Pair) :=
  (Faithful.Payload.cosetCodec (M.n+M.n)).option.put (a.map (GeneratorCoset.project M.action))

def goals (xs : List M.Pair) := xs.flatMap (Driver.frame ∘ M.coset)

def results (xs : List (Option M.Pair)) := xs.flatMap (Driver.frame ∘ M.answer)

def compact (p : M.Pair) := Equalizer.compact (Equalizer.member M.R) p

def shorten (z : Option M.Pair) := BudgetTest.shorten (Equalizer.member M.R) z

def merge (xs : List (Option M.Pair)) := M.shorten (GeneratorCoset.merge xs)

def single (i : Fin M.q) (p : M.Pair) :=
  Equalizer.single M.R.action (M.R.anchor i) p

def spread (I : M.SetOfSlots) (p : M.Pair) :=
  Equalizer.spread (Equalizer.positions M.w) I p

def compute := Equalizer.compute M.R (Faithful.Positions.numbers M.q) (Equalizer.member M.R)

def run (p : M.Pair) := M.compute M.q Finset.univ p

end Model

def model {d : ℕ} (t : Faithful.TopQuestion d) : Model :=
  letI := t.J.eqDenote
  letI := t.J.enumeration
  { S := t.Source
    H := t.J.cover.denote
    Y := t.Space
    source := inferInstance
    base := inferInstance
    eqS := inferInstance
    eqY := inferInstance
    finite := inferInstance
    q := t.q
    n := t.points
    w := t.target
    u := t.faithful
    inj := t.faithful_injective
    R := t.anchors }

end GI.RAM.QuarticProjection.Listed
