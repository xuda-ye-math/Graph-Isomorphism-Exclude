module

public import Isomorphism.LogSquared.CoordinateRAM.PointChartSource

@[expose] public section

/-! # Run the matrix reader on the selected uncompressed orbit representative -/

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
theorem plainOps (a : ∀ i, (y i).D.activeSlots)
    (ha : Spectral.At Γ (fun i => (y i).D.activeRows) a)
    (plain : ∀ i, ¬compress (y i).D (a i))
    {k m a' b' : α → ℕ} (hk : Num Γ k) (hm : Num Γ m)
    (ha' : Num Γ a') (hb' : Num Γ b') (t : ModelPlay.Question) :
    Num Γ (fun i => bit (selectedActions (y i).D
      ((orbits (y i).D).embed ((orbits (y i).D).kind (a i))) (k i) (m i) (a' i) (b' i) t)) := by
  have hb := (orbitData (layers h) a ha).1
  have hc := fun i => Physical.firstPlain (y i).D (a i) (plain i)
  exact readOutcomeActions (layers h) _ hb (fun i => (y i).main) h.scale hc hk hm ha' hb' t

include h in
theorem matrixActions : Branch.LocalOperations Γ (fun i => branch (y i) (r i)) := by
  intro a ha hp k m a' b' hk hm ha' hb' t
  exact plainOps h a ha hp hk hm ha' hb' t

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
