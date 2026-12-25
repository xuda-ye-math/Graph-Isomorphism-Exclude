module

public import Isomorphism.LogSquared.CoordinateRAM.PointPrefixExtend

@[expose] public section

/-! # Keep alphabet lengths available under a change of input ports -/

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
open GI.LogSquared.Positions.Mixed.Chart

theorem Sizes.pull (h : Sizes Γ x) {β : Type} {Δ : Formula.Context β} {e : β → α}
    (inc : Inclusion Γ Δ e) : Sizes Δ (fun i => x (e i)) := by
  let n := fun i => (heavyOrder (x i).D).length
  exact Num.pull (Δ := Δ.bindFin (n ∘ e)) h (fun z => ⟨e z.1,z.2⟩)
    (Option.map inc.port) (by rintro (_|k) z; exact rfl; exact inc.value k z.1)

end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
