module

public import Isomorphism.LogSquared.RelativeRAM.Table.ChiefImage

@[expose] public section

/-! # The concrete chain consumed by the affine solver -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativeRun

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

open TablesRun.Refinement Factors.FirstLayer GI.ChiefStep
variable {α : Type} {Γ : Formula.Context α} {p : α → Problem}

abbrev Problem.chief (u : Problem) :=
  (cover u.x.D u.ρ).liftChain (Series.image u.x.D u.ρ).chain

theorem Known.pulled (k : Known Γ p) (main : GI.CFSG) :
    Word Γ (fun i => TablesRun.Refinement.tape (p i).x.D.base.action (p i).chief) := by
  let D := fun i => cover (p i).x.D (p i).ρ
  have cols : Scan.Batch Γ (fun i => (D i).base.gens.map (First.Factor.visible (D i))) :=
    k.cols
  exact TablesRun.Endpoints.project D (fun i => (Series.image (p i).x.D (p i).ρ).chain)
    k.coords.size k.rows cols (k.chief main)

end GI.LogSquared.Wide.Wire.RelativeRun
end
