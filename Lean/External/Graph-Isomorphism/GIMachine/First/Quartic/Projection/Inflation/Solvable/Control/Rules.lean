module

public import GIMachine.First.Quartic.Projection.Inflation.Solvable.Control.Next
public import GIMachine.Quartic.Solvable.Batch.Rule
public import GIMachine.Quartic.Solvable.Join.Rules

@[expose] public section

/-!
# The instruction set for affine transport

The reply in a forwarding rule is read exclusively from its child.
A scalar rule terminates with a shortened coset. A split, join or
batch has a separate resumption command.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Solvable.Control

open Derivation

structure Positive where
  X : Job
  hn : 0 < X.N.dimension
  out : Bits

structure Abelian extends Positive where
  ha : X.N.Abelian

structure Narrow where
  X : Job
  k : ℕ
  B : X.N.Family k
  out : Bits

structure Terminal where
  X : Job
  hs : X.N.action.Scalar

def Positive.child (t : Positive) := select t.X (t.X.N.search t.hn).decision
def Positive.rule (t : Positive) := forward t.X.packet t.child t.out

def Abelian.child (t : Abelian) := simple t.X (t.X.N.abelianChoice t.hn t.ha)
def Abelian.rule (t : Abelian) := forward t.X.packet t.child t.out

def Narrow.child (t : Narrow) := reduce t.X t.k t.B
def Narrow.rule (t : Narrow) := forward (narrowBody t.X t.k t.B) t.child t.out

def Terminal.reply (t : Terminal) := result t.X.toFrame (t.X.x.scalar t.hs).answer
def Terminal.rule (t : Terminal) : Rule := ⟨t.X.packet,t.reply,none⟩

def method : ℕ → Rule → Prop
  | 0 => fun r => r ∈ Set.range leave
  | 1 => accepts Positive.rule
  | 2 => accepts Abelian.rule
  | 3 => accepts Narrow.rule
  | 4 => accepts Terminal.rule
  | 5 => Join.acceptDivide
  | 6 => Join.accept
  | 7 => Batch.accept
  | _ => fun _ => False

def valid := catalogue 8 method

theorem leave_ok (w : Bits) : valid (prepend 0 (leave w)) :=
  admitted (r := method) (by decide) (show leave w ∈ Set.range leave from ⟨w,rfl⟩)

theorem Positive.ok (x : Positive) : valid (prepend 1 x.rule) :=
  admitted (r := method) (by decide) (show accepts Positive.rule x.rule from ⟨x,rfl⟩)

theorem Abelian.ok (x : Abelian) : valid (prepend 2 x.rule) :=
  admitted (r := method) (by decide) (show accepts Abelian.rule x.rule from ⟨x,rfl⟩)

theorem Narrow.ok (x : Narrow) : valid (prepend 3 x.rule) :=
  admitted (r := method) (by decide) (show accepts Narrow.rule x.rule from ⟨x,rfl⟩)

theorem Terminal.ok (x : Terminal) : valid (prepend 4 x.rule) :=
  admitted (r := method) (by decide) (show accepts Terminal.rule x.rule from ⟨x,rfl⟩)

theorem split_ok (r : Rule) (h : Join.acceptDivide r) : valid (prepend 5 r) :=
  admitted (r := method) (by decide) h

theorem join_ok (r : Rule) (h : Join.accept r) : valid (prepend 6 r) :=
  admitted (r := method) (by decide) h

theorem batch_ok (r : Rule) (h : Batch.accept r) : valid (prepend 7 r) :=
  admitted (r := method) (by decide) h

end GI.RAM.First.Quartic.Inflation.Solvable.Control
