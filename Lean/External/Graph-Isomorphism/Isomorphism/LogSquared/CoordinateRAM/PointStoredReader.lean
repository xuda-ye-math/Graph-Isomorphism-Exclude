module

public import Isomorphism.LogSquared.CoordinateRAM.PointStoredPlan

@[expose] public section

/-! # Read all requested cells from only the sections reached by the scan -/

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
open GI.LogSquared.Positions.Mixed.Chart GI.Position.Batches GI.Vector.Coordinates Module
attribute [local instance] Atlas.rightModule Atlas.rightTower pointType ambientEq

namespace BranchPlan
variable {r : α → ℕ} [∀ i, Fintype (x i).I] {d : ∀ i, (x i).BranchPlan (r i)}
    (u : ∀ i, Stored (d i))

set_option maxHeartbeats 800000 in
theorem cells (h : Names Γ x) (c : CutRow.Colors Γ x) (cap : JobTape.HasRoom Γ x)
    (read : ReadsSections u Γ) : ReadsCells d Γ := by
  intro β Δ e inc t ht gt g
  obtain ⟨m,hm,hb⟩ := cap
  intro δ Θ f j k l hk hl
  have a := savedReader (x := fun i => x (e i)) (fun i => (u (e i)).model)
    (fun i => (d (e i)).layout) (fun i => (u (e i)).left) (fun i => (u (e i)).right)
    (fun i => (u (e i)).src) t (h.pull inc) (c.pull inc) ⟨_,hm.weaken inc,fun i => hb (e i)⟩
    g (read inc t ht gt g) j k l hk hl
  exact a.congr fun i => congrArg (fun w : (x (e (f i))).Batches (r (e (f i))) => Solvable.reply (x (e (f i))).stabilizerAction
    (w (k i) (l i))) ((u (e (f i))).exactTable (t (f i))).symm

end BranchPlan

end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
