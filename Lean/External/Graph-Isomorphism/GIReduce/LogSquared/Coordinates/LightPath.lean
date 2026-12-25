module

public import GIReduce.LogSquared.Coordinates.LightNode

@[expose] public section

/-!
# Light tables along the original prime-field restriction path
-/

namespace GI.LogSquared.Coordinates
open GI.FiniteAlgebra GI.Vector.Coordinates Module Submodule
open GI.LogSquared.Classical GI.LogSquared.Classical.Natural GI.LogSquared.Classical.Twist.Data

variable {E V : Type} [Field E] [AddCommGroup V] [Module E V]

noncomputable section
open GI.Vector.Affine GI.LogSquared.Models

namespace Native

namespace Nonmodular

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d} (R : N.Restriction) (C : R.child.Chief)
    (c : CoverFacts) (main : GI.CFSG)

open scoped TensorProduct
attribute [local instance] Frame.FourthPower.spaceGroup Frame.FourthPower.spaceModule

set_option maxHeartbeats 900000 in
theorem along_path {δ k t : ℕ} (e : C.activeSlots → ℕ)
    (hd : ∏ i, e i ≤ δ) (hi : ∀ i, Simple.minIndex (C.movingType i) ≤ (e i ^ 2)^k)
    (ht : 0 < t) (q : ℕ) (hp : ¬ p ∣ Nat.card N.action.left.range) (x : R.child.VectorPair) :
    let _ := R.child.dimension_pos_iff.mp R.positive
    let _ := Fintype.ofFinite (Whole C c main (orbits C))
    let A := joined C c main
    ∀ B : Tests C c main e hd hi t q,
    let L := entries C c main e hd hi t q ht (R.coprime_image hp) (reuse C c main e hd hi t q B)
    MatchTable.entryWork A x L ≤ (2*N.dimension + δ + 3)^power k t q ∧
    ∀ z, (MatchTable.input A x L).Good (Fintype.card P) z →
      x.Good (Frame.Coordinate.finish C.simple x z) := by
  let _ := R.child.dimension_pos_iff.mp R.positive
  let _ := Fintype.ofFinite (Whole C c main (orbits C))
  refine fun B => ?_
  have ha := table C c main e hd hi t q ht (R.coprime_image hp) (reuse C c main e hd hi t q B) x
  refine ⟨ha.1.trans (Nat.pow_le_pow_left ?_ _),ha.2⟩
  rw [two_mul]
  exact Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add R.child_weight R.child_dimension) _) _

end Nonmodular
end Native
end
end GI.LogSquared.Coordinates

