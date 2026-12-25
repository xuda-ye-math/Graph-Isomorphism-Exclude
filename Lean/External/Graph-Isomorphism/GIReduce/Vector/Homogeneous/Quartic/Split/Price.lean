module

public import GIReduce.Vector.Homogeneous.Quartic.Split.Profile
public import GIReduce.Vector.Homogeneous.Quartic.System.Order
public import GITheory.Bound.Pass.Quartic.Allowance

@[expose] public section

/-!
# The quartic charge for the joint top

The primitive estimate applies to the denoted action, whose group
belongs to the required class even when its permutation cover does not.
-/

noncomputable section

namespace GI.Vector.Homogeneous.Relative

open GI.FiniteAlgebra GI.Abelian GI.FiniteAlgebra.Transport GI.Vector.Homogeneous.Split
open Module

variable {p d n u w t : ℕ} [Fact p.Prime] {P I : Type} [Fintype P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d}
    (A : Relative N u w t) (S : System A.linear A.top.ker I)

open GI.Bound

theorem joint_allowance (T : Branch A.linear A.top.ker) :
    Nat.clog 2 (Nat.card (A.topAndBlocks T.system).range) ≤
      Nat.clog 2 (Nat.card A.Q) + CurrentTop.allowance d (Fintype.card (Fin T.b)) := by
  rw [Fintype.card_fin]
  exact (Nat.clog_mono_right _ (A.joint_card T.system)).trans
    ((Monomial.log_product _ _).trans (Nat.add_le_add_left (T.order A.bounded) _))

end GI.Vector.Homogeneous.Relative
