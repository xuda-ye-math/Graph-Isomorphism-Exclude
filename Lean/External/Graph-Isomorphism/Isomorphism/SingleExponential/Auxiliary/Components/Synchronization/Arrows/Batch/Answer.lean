module

public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.Arrows.Batch.Board
public import Isomorphism.SingleExponential.Auxiliary.SmallTable.Solver

@[expose] public section

/-!
# From archived subgroup answers to the necessary parent table

The table uses the relaxed tests from the failed scan. Its compatibility
supplies ternary closure for every merged cell.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components.Arrows.Branches

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module
open GI.Auxiliary.SingleExponential.Components.Covering
open GI.Auxiliary.SingleExponential.Components.Synchronization
open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double First.Quartic.Inflation First.Affine.Chart BasisRAM Ideals Aggregate
open GI.Auxiliary.SingleExponential.Forest
open scoped GI.RAM.Auxiliary.SingleExponential.Double.Job

open GI.Auxiliary.SingleExponential.Components.Synchronization.Arrows.Routes
open GI.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot
open GI.Auxiliary.Normalization
open GI.FiniteAlgebra.Dispatch
open GI.Auxiliary.SingleExponential.Components.Synchronization.Arrows

variable {p : ℕ} [Fact p.Prime] {G X W : Type} [Group G] [DecidableEq G]
    [Fintype X] [DecidableEq X] [Ring W] [Algebra (ZMod p) W] [Finite W]
    (q : Comparison p G X W) {d : Hand} (A : q.DemandAt d)
    (B : Tree.ThinFailure A q.gens (Fintype.card X) largeLevelC)

abbrev Packet (x : Index (Fintype.card X) B.F.deck.size) :=
  Output (target q A B x.2.1 x.2.2 x.1)

abbrev Raw := ∀ t : Fin (count q A B), Packet q A B (position q A B t)

variable (r : Raw q A B)

/-- Read the dependent reply at a given source, destination and branch. -/
def read (i j : B.F.deck.Index) (z : Slot (Fintype.card X)) : Output (target q A B i j z) :=
  let e := address (Fintype.card X) B.F.deck.size
  (show Packet q A B (z,i,j) from e.symm_apply_apply (z,i,j) ▸ r (e (z,i,j)))

omit [DecidableEq G] in
theorem output {T : Type} (f : ∀ x, Packet q A B x → T)
    (i j : B.F.deck.Index) (z : Slot (Fintype.card X)) :
    f (z,i,j) (read q A B r i j z) =
      f (position q A B (address (Fintype.card X) B.F.deck.size (z,i,j)))
        (r (address (Fintype.card X) B.F.deck.size (z,i,j))) := by
  have h {x y} (e : x = y) (v : Packet q A B x) : f y (e ▸ v) = f x v := by cases e; rfl
  exact h ((address (Fintype.card X) B.F.deck.size).symm_apply_apply (z,i,j)) _

abbrev replies (i j : B.F.deck.Index) (z : Slot (Fintype.card X)) :=
  (read q A B r i j z).answer

abbrev cell (i j : B.F.deck.Index) : Tables.Answer G :=
  Routes.merge B.F.deck i j (replies q A B r i j)

omit [DecidableEq G] in
theorem entries :
    Tables.entries (cell q A B r) = B.tested.T := by
  funext i j
  exact Routes.merge_exact B.F.deck q.u q.faithful i j (replies q A B r i j)
    (fun g => ∃ v, B.F.level.nodeTarget B.v.result.rules i g v)
    (B.tested.entry i j) (fun z => (read q A B r i j z).exact)
    (fun _ _ _ a b c => B.tested.compatible.ternary a b c)

def input : Tables.Input G where
  rows := B.F.deck.size
  action := B.F.deck.action
  cell := cell q A B r
  compatible := (entries q A B r).symm ▸ B.tested.compatible

omit [DecidableEq G] in
theorem solutions : (input q A B r).solutions = Matches B.F.deck.action B.tested.T := by
  change Matches B.F.deck.action (Tables.entries (cell q A B r)) = _
  rw [entries]

def problem : SmallTable.Problem where
  G := G
  s := Fintype.card X
  u := q.u
  faithful := q.faithful
  gens := q.gens
  top := q.top
  t := input q A B r
  bound i j := Routes.short B.F.deck q.u q.faithful i j (replies q A B r i j)

def finish : Nonfull q.goal where
  answer := SmallTable.solver.run (problem q A B r)
  contains := B.tested.keep.trans
    (((SmallTable.solver.good (problem q A B r)).1.trans (solutions q A B r)).symm.subset)
  proper := fun e => B.tested.proper
    (((SmallTable.solver.good (problem q A B r)).1.trans (solutions q A B r)).symm.trans e)

end GI.RAM.Auxiliary.SingleExponential.Components.Arrows.Branches
