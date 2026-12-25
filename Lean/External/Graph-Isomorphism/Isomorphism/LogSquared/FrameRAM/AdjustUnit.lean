module

public import Isomorphism.LogSquared.FrameRAM.AdjustColumn

@[expose] public section

/-! # Only one selected column of the uncorrected lift is needed -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Adjust
open Blocks Matrix
variable {K G : Type} [Field K] [Group G] {c e r : ℕ}
    (T : Twisted K G c e) (i : Fin e) (g : G)

def unit : (Arrays K e e)ˣ :=
  Units.mkOfMulEqOne (InnerMatrix.forward (T.twist g) i (column T i g))
    (InnerMatrix.backward (T.twist g) i (hit T i g).choose (column T i g))
    (mul_eq_one_comm.mp (InnerMatrix.backward_forward _ _ _ _ (hit T i g).choose_spec))

def correction : T.Correction where
  unit := unit T i
  ok h := by
    intro M A
    change T.act h (M*A) * InnerMatrix.forward (T.twist h) i (column T i h) =
      T.act h M * InnerMatrix.forward (T.twist h) i (column T i h) * A
    rw [T.transported,Matrix.mul_assoc,InnerMatrix.intertwines _ (T.scalars h),
      Matrix.mul_assoc]

theorem apply (v : Fin c → K) :
    (Twisted.projective (correction T i) i).act g v =
      (T.act g (Blocks.place i v)).col (column T i g) := by
  let M := Blocks.place i v
  have hm : M * Matrix.single i i (1 : K) = M := by
    rw [← Blocks.place_col]
    exact congrArg (Blocks.place i) (col_place i v)
  have ht := T.transported g M (Matrix.single i i 1)
  rw [hm] at ht
  funext x
  change (T.act g M * T.twist g (Matrix.single i i 1)) x (column T i g) =
    T.act g M x (column T i g)
  rw [← ht]

end Adjust

end GI.LogSquared.FrameRAM
end
