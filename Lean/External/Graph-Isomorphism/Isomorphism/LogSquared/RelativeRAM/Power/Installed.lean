module

public import Isomorphism.LogSquared.RelativeRAM.Power.Origin

@[expose] public section

/-! # Reduce both factor branches to reading the concrete nonalternating catalogue -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativePowerPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

open GI.LogSquared.Wide.Wire.RelativeRun GI.ChiefStep
open GI.RAM.Quartic.Aligned.Common
open GI.Graph.FirstPlans.Frame.Layers (packet columns)
open GI.Quartic.OrdinaryRAM (Call)

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.ShortRead
open GI.LogSquared.Wide.Wire.RelativeFactorPlay
open GI.Graph.FirstPlans.Frame.Layers (legend parentData header parent_header alignOutput)
open GI.Graph.FirstPlans.Frame.Layers.Align (bundle wire_eq output_wire)
open GI.RAM.First.Quartic

def ReadCatalogue (main : GI.CFSG) : Prop :=
  ∀ {α : Type} {Γ : Formula.Context α} {p : α → Problem} {y : ∀ i, RelativeFactorPlay.Request (p i)},
    RelativeFactorPlay.Data Γ p y →
    (∀ i, 1 < (y i).degree) →
    (∀ i, Tables.Fixed.Factor.ShortPower (y i).B (y i).U (p i).x.X.N) →
    ∀ ha : ∀ i, ¬Work.letters (p i) (y i),
    Indexed Γ (fun i => diagram (p i) (y i) main (ha i))

variable {main : GI.CFSG}

theorem children (read : ReadCatalogue main) : ChildRuns main := by
  intro α Γ p y h active narrow ha
  have q := read h active narrow ha
  have play := q.listed (fun i => Work.restricted (p i) (y i)) h.restricted
  exact play.congr
    (fun i => congrArg (p i).x.X.log (source (p i) (y i) main (ha i)))
    (fun i => congrArg (Work.inner (p i) (y i)).result (source (p i) (y i) main (ha i)))

theorem cells (r : Rates) (read : ReadCatalogue main) : CellRuns main r :=
  RelativeJointPlay.cells r (children read)

end GI.LogSquared.Wide.Wire.RelativePowerPlay
end
