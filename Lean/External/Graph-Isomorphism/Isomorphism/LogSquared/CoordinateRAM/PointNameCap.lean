module

public import Isomorphism.LogSquared.CoordinateRAM.PointHeavyFlag
public import GIReduce.LogSquared.Coordinates.PreSourceScan

@[expose] public section

/-! # Pay for the naming transversal from the same row budget -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.FiniteAlgebra GI.Vector.Coordinates GI.Vector.Source GI.Vector.Affine
open GI.LogSquared.Models
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open RowPoints
open scoped _root_.Classical

namespace PositionTape


namespace Branch
variable {b : α → Branch}

theorem nameCap (v : Branch) {n : ℕ}
    (hs : slotProduct v.z.C ^ LocalBudget.exponent ≤ n ^ sourcePower) :
    v.board.costNames ≤ Native.cap v.z.N.action.weight n := by
  rw [v.mass]
  have e := v.z.R.combined_before_source v.z.c v.z.main v.z.O
  have p : 0 < (v.z.R.limit v.z.c v.z.main v.z.O).index := Subgroup.index_pos
  exact ((Nat.le_mul_of_pos_left _ p).trans e).trans (Nat.mul_le_mul_left _ hs)

end Branch
end PositionTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
