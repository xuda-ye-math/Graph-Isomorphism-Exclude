module

public import GIMachine.First.Quartic.Projection.Listed.Model

@[expose] public section

/-!
# A depth-first interpreter for the equalizer

A split stores its unvisited alternatives and the answers already found.
The first return from a successful alternative starts the second half
on precisely that returned coset. A failed first half skips the second.
The answers are accumulated in order, as required by the merger.
-/

namespace GI.RAM.QuarticProjection.Listed.Model

variable (M : Model)

structure Batch where
  depth : ℕ
  left : M.SetOfSlots
  right : M.SetOfSlots
  todo : List M.Pair
  answers : List (Option M.Pair)

inductive Task
  | test (depth : ℕ) (I : M.SetOfSlots) (p : M.Pair)
  | scan (b : M.Batch)
  | value (z : Option M.Pair)

abbrev Stack := List (Bool × M.Batch)
abbrev State := M.Task × M.Stack

def half (I : M.SetOfSlots) :=
  (Faithful.Positions.numbers M.q).first I (I.card/2)

abbrev Leaf := Fin M.q → M.Pair → Option M.Pair

def start (L : M.Leaf) : ℕ → M.SetOfSlots → M.Pair → M.Task
  | 0, _, p => .value (some (M.compact p))
  | n+1, I, p =>
    if I.card = 0 then .value (M.shorten (some (M.compact p)))
    else if h : I.card = 1 then
      .value (M.shorten (L (Tables.Subset.Domain.single I h) (M.compact p)))
    else
      let J := M.half I
      .scan ⟨n,J,I \ J,M.spread J (M.compact p),[]⟩

variable {M}

def Batch.add (b : M.Batch) (z : Option M.Pair) : M.Batch :=
  { b with answers := b.answers ++ [z] }

def Batch.prepend (b : M.Batch) (p : M.Pair) : M.Batch :=
  { b with todo := p :: b.todo }

variable (M)

/-- The Boolean in a suspended frame records whether a second test is
still pending. A terminal state with no frames is stationary. -/
def move (L : M.Leaf) : M.State → M.State
  | (.test n I p,s) => (M.start L n I p,s)
  | (.scan b,s) =>
    match b.todo with
    | [] => (.value (M.merge b.answers),s)
    | p::ps => (.test b.depth b.left p,(true,{ b with todo := ps })::s)
  | (.value z,[]) => (.value z,[])
  | (.value (some p),(true,b)::s) => (.test b.depth b.right p,(false,b)::s)
  | (.value z,(_,b)::s) => (.scan (b.add z),s)

def initial (p : M.Pair) : M.State := (.test M.q Finset.univ p,[])

theorem finish_stable (L : M.Leaf) (z : Option M.Pair) :
    M.move L (.value z,[]) = (.value z,[]) := rfl

end GI.RAM.QuarticProjection.Listed.Model

