module

public import Isomorphism.LogSquared.CoordinateRAM.PointVectorSource
public import Isomorphism.LogSquared.CoordinateRAM.PointVectorJob

@[expose] public section

/-! # Read heavy alphabet sizes by visiting the heavy sites in order -/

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
open GI.LogSquared.Positions.Mixed.Chart GI.Position.Equalizer
def SizeAt (Γ : Formula.Context α) (x : α → PointBoard) :=
  ∀ j : ∀ i, Heavy (x i).A (x i).w (x i).u,
    Num Γ (fun i => ((x i).numberAt (j i).val).val) →
      Num Γ (fun i => (x i).heavySize (j i))
theorem Names.readSizes (h : Names Γ x) (f : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e → SizeAt Δ (fun i => x (e i))) : Sizes Γ x := by
  let m := fun i => (heavyOrder (x i).D).length
  exact f (PrefixRead.extendBy Γ m) (fun z => (heavyOrder (x z.1).D).get z.2) h.heavyList.entries

end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
