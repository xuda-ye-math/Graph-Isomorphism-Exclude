module

public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.Arrows.Batch.Program
public import GIReduce.Auxiliary.SingleExponential.Components.Synchronization.Arrows.Batch.Merge
public import GIReduce.Auxiliary.SingleExponential.Components.Synchronization.Arrows.LargeTable

@[expose] public section

/-!
# The ordinary requests at a failed large level

The row stabilizer fixes the source center, so its commutator subgroup
also fixes the field on that center. The price is charged to the original
demand independently of the number of repeated padding branches.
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

variable {p : ℕ} [Fact p.Prime] {G X W : Type} [Group G] [DecidableEq G]
    [Fintype X] [DecidableEq X] [Ring W] [Algebra (ZMod p) W] [Finite W]
    (q : Comparison p G X W) {d : Hand} (A : q.DemandAt d)
    (B : Tree.ThinFailure A q.gens (Fintype.card X) largeLevelC)

omit [DecidableEq G] in
theorem fixes (i : B.F.deck.Index) :
    N B.F.deck i ≤ fieldStab (vertex q.P q.R d).motion (Tree.deckCenter A B.F.deck i) := by
  let : IsSemisimpleRing (vertex q.P q.R d).coeff := q.semisimple d
  apply Derived.fixes
  intro g hg
  change B.F.deck.action.act i g = i at hg
  exact (Tree.deckCenter_equivariant A B.F.below i g).symm.trans (congrArg _ hg)

abbrev Index (s b : ℕ) := Slot s × Fin b × Fin b

/-- First the branch number, then source and destination in row-major order. -/
def address (s b : ℕ) : Index s b ≃ Fin (2 ^ (2 * s) * (b * b)) :=
  (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv

abbrev count := 2 ^ (2 * Fintype.card X) * (B.F.deck.size * B.F.deck.size)

abbrev position (k : Fin (count q A B)) := (address (Fintype.card X) B.F.deck.size).symm k

abbrev labels (i : B.F.deck.Index) := gens B.F.deck q.u q.faithful i

abbrev target (i j : B.F.deck.Index) (z : Slot (Fintype.card X)) :=
  branchSet (q := q) B i (N B.F.deck i) (offset B.F.deck i j z)

abbrev request (k : BranchProgram) (i j : B.F.deck.Index) (z : Slot (Fintype.card X)) :=
  k q A B i j (N B.F.deck i) (labels q A B i) (offset B.F.deck i j z)
    (le B.F.deck i) (fixes q A B i) (gens_top B.F.deck q.u q.faithful i)
    (moves B.F.deck i j z)

variable (k : BranchProgram) {M c : ℕ} (hc : 32 ≤ c)
    (b : Tree.SquarePaid A (Fintype.card X) (M - 1)) (hs : 1 ≤ Fintype.card X)

def schedule : Direct q M c where
  t := eighthRoot B.F.deck.size
  ht := B.F.orbit hs
  n := count q A B
  count := B.count hs hc le_rfl
  m := A.size
  N t := N B.F.deck (position q A B t).2.1
  l t := labels q A B (position q A B t).2.1
  S t := target q A B (position q A B t).2.1 (position q A B t).2.2 (position q A B t).1
  request t := request q A B k (position q A B t).2.1 (position q A B t).2.2 (position q A B t).1
  small _ := (B.F.price hs b (Request.size _)).trans
    (Nat.pow_le_pow_left (Nat.sub_le M 1) 2)

end GI.RAM.Auxiliary.SingleExponential.Components.Arrows.Branches
