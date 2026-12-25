module

public import Isomorphism.LogSquared.CoordinateRAM.CompareAt

@[expose] public section

/-! # Recover stationary tests from the displayed coefficients of selected forms -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.LogSquared.Wide.Wire.RecoveryPlay
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates.Native
open GI.Vector.Coordinates.Decompose.Effective
open scoped _root_.Classical
variable {y : α → ChiefJob} (h : ChartData Γ y)

open GI.RAM.First.Quartic.Inflation.Affine


set_option maxHeartbeats 175000 in
theorem minors (forms : FormEntries) : MinorTest := by
  intro α Γ y h a ha f g hg i j hi hj r s hr hs
  exact compareAt y h a ha g hg
    (fun z => Physical.trialForm (y z).D (y z).covers (y z).main (a z) (f z) (i z))
    (fun z => Physical.trialForm (y z).D (y z).covers (y z).main (a z) (f z) (j z))
    (@forms α Γ y h a ha f i hi) (@forms α Γ y h a ha f j hj) r s hr hs
    (fun z => Physical.minorAt (y z).D (y z).covers (y z).main (a z) (f z) (g z) (i z) (j z) (r z) (s z))
    (fun z => Physical.readableMinor
      (y z).D (y z).covers (y z).main (a z) (f z) (g z) (i z) (j z) (r z) (s z))

theorem recover_entries (counts : LineCounts) (forms : FormEntries) (fixed : FixedVisible) :
    Renders := recover_minors counts (minors forms) fixed

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
