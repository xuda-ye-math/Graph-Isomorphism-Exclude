module

public import GIE.Backend.Dispatch
public import GIE.Vectors.Induced
public import GIE.Slots.Leaf
public import Isomorphism.LogSquared.LeafRAM.Reach

@[expose] public section

/-! # One induced table for a positive simple module -/

noncomputable section
namespace GIE.Vectors

open GI GI.LogSquared.Wide.Wire.LeafPlay GI.FiniteAlgebra.Transport

structure Simple where
  root : Root
  degree : 5 ≤ root.d
  small : GammaHat root.d root.N.G
  coprime : Nat.Coprime root.p (Nat.card root.N.G)
  source : root.N.V
  target : root.N.V

namespace Simple

abbrev Row (q : Simple) := q.root.last.Row
abbrev atSize (q : Simple) := q.root.last.reps.length
variable {l : ℕ} (main : GI.CFSG) (L : Backend.Leaves l Slots.exponent)
    (S : Backend.Tables l) (q : Simple)

def group : Acting q.root.N.G q.root.s q.root.d :=
  ⟨q.root.act,q.root.view.faithful,q.root.N.gens,q.root.N.generated,q.small,q.degree⟩

def ask (i j : q.Row) : Pair Slots.exponent :=
  let w := Slots.slots main q.root q.coprime
  ⟨q.root.leaf w,q.degree,q.root.bounded w q.small,
    q.root.last.row q.source i,q.root.last.row q.target j⟩

def grid : Cells q.root.N.G q.atSize :=
  Induced.assemble q.root.last q.source q.target
    (fun i j => (L.solve (q.ask main i j)).data) (fun i j => L.correct (q.ask main i j))

theorem grid_exact :
    (q.grid main L).solutions = {g | q.root.N.action.act g q.source = q.target} :=
  Induced.exact q.root.last q.source q.target
    (fun i j => (L.solve (q.ask main i j)).data)
    (fun i j => L.correct (q.ask main i j)) q.root.simple

def solve : Fiber {g | q.root.N.action.act g q.source = q.target} ((q.root.s+1)^2) :=
  ((q.group.table (q.grid main L)).result S).ofEq (q.grid_exact main L)

end Simple
end GIE.Vectors
