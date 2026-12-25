module

public import Isomorphism.LogSquared.CoordinateRAM.PointRosterFiber

@[expose] public section

/-! # Traverse each fiber with its original site numbers -/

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

open GI.Position.Equalizer
namespace RosterRead

namespace Fiber
variable {z : ∀ i, (x i).X} (h : Fiber Γ x z)
include h

theorem count : Num Γ (fun i => (fiber (x i) (z i)).length) :=
  @Archive.Visible.count α Γ (fun i => line (x i) (z i)) (fun i p => tag (x i) p.val)
    (fun i => fiber (x i) (z i)) h

theorem sites : Known (Γ.bindFin fun i => (fiber (x i) (z i)).length)
    (fun i => x i.1) (fun i => ((fiber (x i.1) (z i.1)).get i.2).val) :=
  @Archive.Visible.entries α Γ (fun i => line (x i) (z i)) (fun i p => tag (x i) p.val)
    (fun i => fiber (x i) (z i)) h

theorem lift (n : α → ℕ) :
    Fiber (Γ.bindFin n) (fun i => x i.1) (fun i => z i.1) :=
  @Archive.Visible.liftFin α Γ (fun i => line (x i) (z i)) (fun i p => tag (x i) p.val)
    (fun i => fiber (x i) (z i)) h n

end Fiber

end RosterRead
end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
