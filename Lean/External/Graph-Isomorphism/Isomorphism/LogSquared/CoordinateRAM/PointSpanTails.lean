module

public import Isomorphism.LogSquared.CoordinateRAM.PointRosterDelivery

@[expose] public section

/-! # Right representatives of the heavy core in a reached batch -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open GI.RAM.First.Quartic.Inflation.Affine.Mixed

namespace PointBoard
variable {x : α → PointBoard}
open GI.LogSquared.Positions.Mixed.Chart GI.Position.Batches
open GI.RAM.First.Affine.Chart GI.RAM.QuarticProjection
open GI.RAM.First.Quartic.LabelScheme GI.RAM.ShortRead
attribute [local instance] pointType ambientEq

open GI.LogSquared.Positions.Mixed
namespace BranchPlan

namespace Reached
variable {a : PointBoard} [Fintype a.I] {r : ℕ} {d : a.BranchPlan r} (l : Reached d)

abbrev coreGroup := (heavyCore a.D).comap l.Batch.subtype
abbrev coreMember := idleLight a.D l.Batch.subtype
abbrev coreInput := batchList a.D d.layout a.s l.k
abbrev coreTails := tails l.coreGroup l.coreMember (core_test a.D l.k)
  l.coreInput (2 ^ (extra * (r^2 + (a.u+2))))

theorem core_iff (g : l.Batch) : a.quiet g.val ↔ g ∈ l.coreGroup := by
  rw [← core_test a.D l.k g,idleLight,decide_eq_true_eq]
  rfl

theorem core_bound : l.coreGroup.index ≤ rowCap a.u r :=
  (core_index a.D d.layout l.k).trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_left ..))

theorem core_order :
    tails l.coreGroup l.coreMember (core_test a.D l.k) l.coreInput (rowCap a.u r) =
      l.coreTails := by
  let _ : Finite a.D.lifted.ambient := Finite.of_injective _ a.D.lifted.mixed_faithful
  exact (sameScan l.coreGroup l.coreMember (core_test a.D l.k) l.coreInput
    (batchList_top a.D d.layout a.s l.k) l.core_bound (core_index a.D d.layout l.k)).1

end Reached

end BranchPlan
end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
