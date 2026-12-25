module

public import GIReduce.LogSquared.Coordinates.LightPolynomial

@[expose] public section

/-!
# Nonmodular leaf reduction from the original slot dimensions alone
-/

namespace GI.LogSquared.Coordinates
open GI.FiniteAlgebra GI.Vector.Coordinates Module Submodule
open GI.LogSquared.Classical GI.LogSquared.Classical.Natural GI.LogSquared.Classical.Twist.Data

variable {E V : Type} [Field E] [AddCommGroup V] [Module E V]

noncomputable section
open GI.Vector.Affine GI.LogSquared.Models

namespace Native

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} (C : N.Chief) (i : C.activeSlots)

open scoped TensorProduct
attribute [local instance] Frame.FourthPower.spaceGroup Frame.FourthPower.spaceModule
variable [Nontrivial N.V] [DecidableEq P] (c : CoverFacts) (main : GI.CFSG)

open GI.Vector.Source GI.Position.Batches
variable (a : (joined C c main).I)

namespace Nonmodular
open PreSource
variable [Fintype (Whole C c main (orbits C))]
    {δ k : ℕ} (e : C.activeSlots → ℕ)
    (hd : ∏ i, e i ≤ δ) (hi : ∀ i, Simple.minIndex (C.movingType i) ≤ (e i ^ 2)^k)

variable (t q : ℕ) (ht : 0 < t) (hp : ¬ p ∣ Nat.card N.action.left.range)
    (B : Compare C c main e hd hi t q)

def entries :
    MatchTable.Local (N := N) (joined C c main)
      (rowCost N.action.weight N.dimension δ k t q) := by
  intro x i
  apply MatchTable.numbered
  exact solve C c main _ e hd hi t q ht hp B _ _

set_option maxHeartbeats 900000 in
include hd hi ht hp B in
/-- The external estimate is used once per original active slot. Only
the linear image must have order prime to p. This prices table entries,
including scalar correction, conditional on the light comparisons. The
table matching algorithm and its bit cost are separate obligations. -/
theorem table (x : N.VectorPair) :
    let A := joined C c main
    let L := entries C c main e hd hi t q ht hp B
    MatchTable.entryWork A x L ≤ (N.action.weight + N.dimension + δ + 3)^power k t q ∧
    ∀ z, (MatchTable.input A x L).Good (Fintype.card P) z →
      x.Good (Frame.Coordinate.finish C.simple x z) := by
  let A := joined C c main
  let L := entries C c main e hd hi t q ht hp B
  exact ⟨(MatchTable.work A x L _ _ (bounds C c main).1).trans (polynomial _ _ _ _ _ _),
    MatchTable.correct A x L C.simple⟩

end Nonmodular
end Native
end

end GI.LogSquared.Coordinates

