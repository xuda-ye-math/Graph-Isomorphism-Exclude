module

public import Isomorphism.LogSquared.CoordinateRAM.PointMatrixJob
public import Isomorphism.LogSquared.CoordinateRAM.PointPairSource

@[expose] public section

/-! # Read the pairing on the first uncompressed representative -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Quartic GI.LogSquared.Wide.Wire.RecoveryPlay
open GI.LogSquared.Models GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.Vector.Source GI.RAM.First.Quartic.Inflation.Affine
open GI.RAM.First.Quartic.LabelScheme
attribute [local instance] GI.Vector.Affine.Frame.FourthPower.spaceGroup
  GI.Vector.Affine.Frame.FourthPower.spaceModule
open scoped _root_.Classical


namespace JobTape
open GI.RAM.First.Quartic.OrbitScan GI.Vector.Coordinates PositionTape
variable {y : α → ChiefJob} (h : ChartData Γ y)
    (r : ∀ i, Index (y i)) (hr : Num Γ (fun i => (r i).val))


include h in
theorem plainPair (a : ∀ i, (y i).D.activeSlots)
    (ha : Spectral.At Γ (fun i => (y i).D.activeRows) a)
    (plain : ∀ i, ¬compress (y i).D (a i))
    {k m : α → ℕ} (hk : Num Γ k) (hm : Num Γ m) :
    Num Γ (fun i => bit (selectedPair (y i).D
      ((orbits (y i).D).embed ((orbits (y i).D).kind (a i))) (k i) (m i))) := by
  have hb := (orbitData (layers h) a ha).1
  have hc := fun i => Physical.firstPlain (y i).D (a i) (plain i)
  exact readOutcomePair (layers h) _ hb (fun i => (y i).main) h.scale hc hk hm

include h in
theorem pairJob : Branch.NaturalPairings Γ (fun i => branch (y i) (r i)) := by
  intro a ha hp k m hk hm
  exact plainPair h a ha hp hk hm

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
