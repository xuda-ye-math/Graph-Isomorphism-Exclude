module

public import GIReduce.LogSquared.Coordinates.NativeGather

@[expose] public section

/-!
# Matching at a refined family with one allowance for all branch replies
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

variable {H X : Type} [Group H] [Finite X] (S : Origin H N.action)
    (π : H →* Equiv.Perm X) (hπ : Function.Injective π)
    {n : ℕ} (hn : Nat.card X ≤ n) {t : ℕ} (ht : 0 < t)
    (x : N.VectorPair) (B : let _ := Fintype.ofFinite (Whole C c main (orbits C))
      ∀ j, BranchSolver C c main j t)

def cellBudget (d m n t : ℕ) :=
  GI.LogSquaredBudget (1024*t) (Row.polynomialPower*t + (132+widthPower)*2) (m+n) d

private theorem charge (a b k m d : ℕ) :
    (m+2)^k * GI.LogSquaredBudget a b m d =
      GI.LogSquaredBudget a (b+k) m d := by
  unfold GI.LogSquaredBudget
  rw [pow_add (m+2) b k]
  ac_rfl

set_option maxHeartbeats 700000 in
include S hπ hn ht in
theorem leaf :
    let _ := Fintype.ofFinite (Whole C c main (orbits C))
    let A := joined C c main
    let L := localEntries C c main S π hπ hn ht B
    MatchTable.entryWork A x L ≤ cellBudget d N.action.weight n t ∧
    ∀ z, (MatchTable.input A x L).Good (Fintype.card P) z →
      x.Good (Frame.Coordinate.finish C.simple x z) := by
  let _ := Fintype.ofFinite (Whole C c main (orbits C))
  let A := joined C c main
  let L := localEntries C c main S π hπ hn ht B
  refine ⟨(MatchTable.work A x L _ _ (bounds C c main).1).trans ?_,
    MatchTable.correct A x L C.simple⟩
  have h : N.action.weight ≤ N.action.weight + n + 2 := by omega
  apply le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h _))
  exact (charge (1024*t) (Row.polynomialPower*t) ((132+widthPower)*2)
    (N.action.weight+n) d).le

end Native
end

end GI.LogSquared.Coordinates

