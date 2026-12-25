module

public import GIReduce.LogSquared.Coordinates.Numbered

@[expose] public section

/-!
# Combining genuine branch answers under the squared-logarithm allowance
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

variable [Fintype (Whole C c main (orbits C))]

def allowance (t : ℕ) :=
  2^(t * (original C c main a).scalarCharge c main (orbits C))

abbrev branchGroup : Subgroup ((joined C c main).labels.stabilizer a) := cut C c main a

abbrev BranchSolver (t : ℕ) :=
  ∀ v w, Dispatch.Result (Genuine.restricted ((joined C c main).fixed a)
    (branchGroup C c main a) v w) 0 (allowance C c main a t)

variable {H X : Type} [Group H] [Finite X] (S : Origin H N.action)
    (π : H →* Equiv.Perm X) (hπ : Function.Injective π)
    {n : ℕ} (hn : Nat.card X ≤ n) {t : ℕ} (ht : 0 < t)

def bulk (d m n t : ℕ) :=
  GI.LogSquaredBudget (1024*t) (Row.polynomialPower*t) (m+n) d

include S hπ ht hn in
theorem branch_expense :
    (representativesAt C c main a n).length * allowance C c main a t ≤
      bulk d N.action.weight n t := by
  rw [(searched C c main a S π hπ hn).2.1]
  exact ((original C c main a).expense_scaled c main (orbits C) S π hπ t ht).trans
    (GI.LogSquaredBudget.mono (Nat.add_le_add_left hn _) le_rfl)

def full (B : BranchSolver C c main a t) (v w : (joined C c main).W a) :
    Dispatch.Result (Genuine.solutions ((joined C c main).fixed a) v w)
      0 (bulk d N.action.weight n t) :=
  let output := (searched C c main a S π hπ hn).1
  (Genuine.gather _ _ v w _ output.covers (B v)).relax
    (branch_expense C c main a S π hπ hn ht)

def localEntries (B : ∀ j, BranchSolver C c main j t) :
    MatchTable.Local (N := N) (joined C c main) (bulk d N.action.weight n t) := by
  intro y k
  apply MatchTable.numbered
  exact full C c main _ S π hπ hn ht (B _) _ _

end Native
end

end GI.LogSquared.Coordinates

