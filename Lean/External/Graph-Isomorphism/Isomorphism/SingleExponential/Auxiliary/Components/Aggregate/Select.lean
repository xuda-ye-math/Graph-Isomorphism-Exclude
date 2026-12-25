module

public import Isomorphism.SingleExponential.Auxiliary.Components.Aggregate.Seed

@[expose] public section

/-!
# Routing a proper endpoint projection

At a large rectangle keep the direct projected cosets. At a small
rectangle first compare the aggregate annihilator ranks. Return a
proper restriction on failure. On success retain a paid transitive
system of native corner prescriptions.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module

open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double
open First.Quartic.Inflation BasisRAM

open Ideals Aggregate

namespace Comparison

variable {p : ℕ} [Fact p.Prime] {G X W : Type} [Group G] [DecidableEq G]
    [Fintype X] [DecidableEq X] [Ring W] [Algebra (ZMod p) W]
    [Finite W] [DecidableEq W] (q : Comparison p G X W)

structure Capacity (m : ℕ) : Prop where
  space : q.dimension ≤ m
  first : q.aBasis.1 ≤ m
  second : q.bBasis.1 ≤ m

omit [DecidableEq G] [DecidableEq W] [Finite W] in
theorem Capacity.coeff {m : ℕ} (h : q.Capacity m) (d : Hand) :
    finrank (ZMod p) (q.side d).coeff ≤ m := by
  cases d
  · exact ((finrank_eq_card_basis q.aBasis.2).trans (Fintype.card_fin _)).le.trans h.first
  · exact ((finrank_eq_card_basis q.bBasis.2).trans (Fintype.card_fin _)).le.trans h.second

abbrev DemandAt (d : Hand) := Demand q.P q.R q.x.val q.y.val d

inductive Selection (m : ℕ)
  | cut (u : Nonfull q.goal)
  | selected (d : Hand) (A : q.DemandAt d) (paid : A.Paid (Fintype.card X) m)

omit [DecidableEq G] [DecidableEq W] [Finite W] in
theorem semisimple (d : Hand) : IsSemisimpleRing (q.side d).coeff := by
  cases d
  · exact q.first
  · exact q.second

variable [Finite G] (f : ¬q.full) (d : Hand) (e : q.individual)
    (b : Aggregate.loss d (q.focus f) (q.focusIndex f) q.x.val)

abbrev grouping := Aggregate.deck d (q.focus f) (q.focusIndex f) q.gens q.top q.u q.faithful q.V

omit [DecidableEq G] in
include e b in
theorem cluster (small : ¬q.direct f d) :
    Cluster q.V q.x.val q.y.val d (q.focus f) (q.focusIndex f) (q.grouping f d) :=
  Aggregate.cluster d _ _ q.gens q.top q.u q.faithful q.invariant q.x.property q.y.property
    e (nonzero b) (lt_of_not_ge small)

variable {m : ℕ} (h : q.Capacity m) (S : SmallTable.Solver)

omit [DecidableEq G] in
include h in
theorem charge : (q.grouping f d).size * Aggregate.cost d (q.focus f) (q.focusIndex f) ≤
    2^(3*Fintype.card X+1)*m :=
  total_charge d _ _ q.gens q.top q.u q.faithful q.invariant
    (q.rank.le.trans h.space) (h.coeff q d)

open scoped Classical

def narrow (small : ¬q.direct f d) : q.Selection m :=
  let c := q.cluster f d e b small
  let := q.semisimple d
  if t : c.pattern.colors = Set.univ then
    .selected d (c.demand (q.localBasis d) t)
      (c.paid _ _ (h.coeff q d) (q.charge f d h))
  else
    .cut (c.cut q.u q.faithful q.gens q.top S t)

def selectAt : q.Selection m :=
  if t : q.direct f d then
    .selected d (directLeaves _ _ _ (q.witnesses e) b)
      (direct_paid _ _ _ _ _ _ q.invariant (q.rank.le.trans h.space) t)
  else q.narrow f d e b h S t

def select : q.Selection m :=
  if t : q.chooseRight f then q.selectAt f .right e (q.properRight f t) h S
  else q.selectAt f .left e (q.properLeft f t) h S

end Comparison

end GI.RAM.Auxiliary.SingleExponential.Components
