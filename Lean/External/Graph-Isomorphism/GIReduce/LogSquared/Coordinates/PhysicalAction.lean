module

public import GIReduce.LogSquared.Coordinates.LabelCell

@[expose] public section

/-! # Physical action is independent of the vector pair -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native

open GI.FiniteAlgebra GI.Vector.Coordinates GI.Vector.Affine
open GI.Vector.Affine.Frame
attribute [local instance] FourthPower.spaceGroup FourthPower.spaceModule

variable {p d b m : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d} {F : Type} [Field F] [Algebra N.powerBase.K F]
    (A : GI.Vector.Coordinates.Family (N.actionOver F))

namespace GenuineRow

theorem action (S : Solver A b) (e : Fin m ≃ Fin (Fintype.card A.I)) (x : N.VectorPair)
    (l : Fin m ≃ A.I) (h : ∀ i, A.numbering (e i) = l i) :
    (ordered A S e x).action = A.relabel l := by
  ext i g
  apply congrArg Fin.val
  apply l.injective
  exact (h (e.symm (A.numbered.labels.act (e i) g))).symm.trans
    ((congrArg A.numbering (e.apply_symm_apply _)).trans
      ((A.relabel_eq A.numbering (e i) g).trans
        ((congrArg (fun a => A.labels.act a g) (h i)).trans (A.relabel_eq l i g).symm)))

end GenuineRow

end GI.LogSquared.Coordinates.Native
end
