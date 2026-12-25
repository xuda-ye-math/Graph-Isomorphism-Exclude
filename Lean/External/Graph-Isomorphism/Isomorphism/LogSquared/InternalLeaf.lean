module

public import Isomorphism.LogSquared.InternalCost

@[expose] public section

/-!
# A homogeneous service with no dependence on structural passes

The original source is used in a proof of a numerical inequality.
The scalar procedure uses that inequality, then the packed action
and its cyclic kernel suffice for matching the entire table.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native
open GI.FiniteAlgebra GI.Vector.Affine GI.LogSquared.Models
open GI.Vector.Source GI.Position.Batches
open GI.LogSquared.Positions.Mixed.Chart
open scoped GI.LogSquared.Positions.Mixed.Chart
open scoped TensorProduct
attribute [local instance] Frame.FourthPower.spaceGroup Frame.FourthPower.spaceModule
variable {p d s k r : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d} (C : N.Chief) (main : GI.CFSG)

variable [Nontrivial N.V] (c : CoverFacts) (f : PolarFacts)
    [Fintype (Whole C c main (orbits C))]
    (A : Central.Pack N.initial Chief.tablePower r)
    (B : Cyclic.Block) (h : N.Envelope k s) (u : GI.LogSquared.Chief.FromCover N s)
    (x : N.VectorPair)

def expenseA (k c i j : ℕ) := perA k (1024*i)
    (Row.polynomialPower*i + (132+widthPower)*2 + ScalarRates.overhead j)
    + ScalarTable.feeA (ScalarTable.cap k (132+widthPower)) c

def expenseB (k c i j : ℕ) := perB k
    (Row.polynomialPower*i + (132+widthPower)*2 + ScalarRates.overhead j)
    + ScalarTable.feeB (ScalarTable.cap k (132+widthPower)) c + 1

def packLeaf {b i j : ℕ} (L : MatchTable.Local (joined C c main) b)
    (he : MatchTable.entryWork (joined C c main) x L ≤
      correctedBudget d N.action.weight (s+N.dimension) i j) :
    {z : N.Raw × ℕ // x.Good z.1 ∧ z.2 ≤
      LogSquaredBudget (expenseA k B.fee i j) (expenseB k B.fee i j) s d} := by
  let y := directTable C main c A B h x L
  have ht := he.trans (convert_price h (1024*i)
    (Row.polynomialPower*i + (132+widthPower)*2 + ScalarRates.overhead j))
  have hz := LogSquaredBudget.sum ht (direct_fee C main c A B h x L)
  exact ⟨(Frame.Coordinate.finish C.simple x y.1,
    MatchTable.entryWork (joined C c main) x L + y.2),direct_good C main c A B h x L,hz⟩

end GI.LogSquared.Coordinates.Native
