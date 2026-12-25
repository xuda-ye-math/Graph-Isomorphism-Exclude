module

public import Isomorphism.LogSquared.PowerRAM.Catalogue

@[expose] public section

/-! # Identify the route of the genuine factor child, including its initial matrix -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.PowerPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

open GI.LogSquared.Wide.Wire.TablesRun GI.ChiefStep
open GI.RAM.Quartic.Aligned.Common
open GI.Graph.FirstPlans.Frame.Layers (packet columns)
open GI.Quartic.OrdinaryRAM (Call)

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.ShortRead
open GI.LogSquared.Wide.Wire.FactorPlay
open GI.Graph.FirstPlans.Frame.Layers (legend parentData header parent_header alignOutput)
open GI.Graph.FirstPlans.Frame.Layers.Align (bundle wire_eq output_wire)
open GI.RAM.First.Quartic

open GI.Tables.Fixed.Joint

variable (z : Problem) (t : FactorPlay.Request z) (main : GI.CFSG)
    (ha : ¬Work.letters z t)

abbrev diagram : Diagram := by
  letI : Finite z.x.H := Finite.of_injective z.x.D.base.action z.x.D.base.injective
  let a := Joint.Section.ofJob z.x.D t
  exact catalogue (Work.inner z t) a.action (Factors.active a.seed) main
    (Factors.simple_copies a.seed) ha (a.orbits.layer.positive a.a)
    (Factors.active_transitive a.seed) z.he

theorem source : (diagram z t main ha).send (Work.restricted z t) = Work.child z t main ha := by
  let : Finite z.x.H := Finite.of_injective z.x.D.base.action z.x.D.base.injective
  let a := Joint.Section.ofJob z.x.D t
  exact catalogue_send (Work.inner z t) a.action (Factors.active a.seed) main
    (Factors.simple_copies a.seed) ha (a.orbits.layer.positive a.a)
    (Factors.active_transitive a.seed) z.he (Work.restricted z t)

end GI.LogSquared.Wide.Wire.PowerPlay
end
