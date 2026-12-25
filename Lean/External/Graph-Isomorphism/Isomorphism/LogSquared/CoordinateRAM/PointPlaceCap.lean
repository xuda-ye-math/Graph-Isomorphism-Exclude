module

public import Isomorphism.LogSquared.CoordinateRAM.PointNameCap
public import GIReduce.LogSquared.Coordinates.LightCost

@[expose] public section

/-! # Bound the subset traversal by an observable polynomial in the dimension -/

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

theorem placeCap (hm : Num Γ (fun i => (b i).z.N.action.weight)) :
    ∃ m, Num Γ m ∧ ∀ i, 2 ^ Fintype.card (b i).board.X ≤ m i :=
  ⟨_,Cap.fixed_power (hm.add (Num.const Γ 2)) 258,fun i =>
    (Nat.pow_le_pow_right (by decide : 0 < 2) (b i).slots).trans
      (Native.slots_power (b i).z.N.action.weight)⟩

end Branch
end PositionTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
