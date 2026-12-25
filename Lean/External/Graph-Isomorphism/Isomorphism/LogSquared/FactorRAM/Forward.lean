module

public import Isomorphism.LogSquared.FactorRAM.Domain

@[expose] public section

/-! # Preserving generator order and point numbering in the quotient image -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.FactorPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

open GI.LogSquared.Wide.Wire.TablesRun GI.ChiefStep Factors.FirstLayer
open GI.RAM.Quartic.Aligned.Common
open GI.Graph.FirstPlans.Frame.Layers (packet columns)
open GI.Quartic.OrdinaryRAM (Call)

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Wide.Wire.Cascade (allowance capacity)

open GI.RAM.First.Affine.Chart
open GI.RAM.First.Quartic.Inflation.Affine.Height

namespace Display
variable {d s : ℕ} {H : Type} [Group H] (u : Joint.Section d s H) (w : u.Seed)

def image : Atom.View where
  G := w.T
  X := (Factors.exposed w).X
  eqG := w.equality
  D := Factors.domain w
  n := (terminal u w).n
  e := (terminal u w).e
  order := (terminal u w).order

instance simple : IsSimpleGroup (image u w).G := w.props.1
instance perfect : Group.IsPerfect (image u w).G := w.props.2

theorem apply_project (g : w.K) :
    (image u w).act (Seed.sectionProject u w g) =
      (terminal u w).act (Factors.forward w g) := by
  change (terminal u w).e.permCongrHom ((Factors.domain w).ρ.toPerm
    (Factors.projection w g)) =
    (terminal u w).e.permCongrHom ((Factors.exposed w).domain.ρ.toPerm (Factors.forward w g))
  rw [Factors.domain,Service.Exposure.domain,RightAction.toPerm_ofPerm,
    RightAction.toPerm_ofPerm]
  exact congrArg (fun a : (Factors.exposed w).A => (terminal u w).e.permCongrHom a.val)
    (Factors.onSeed_project w g)

theorem projected : w.generators.map (image u w).act =
    w.groupGens.map ((terminal u w).act.comp (Factors.forward w)) := by
  erw [← Seed.sectionGenerators_map u w,List.map_map]
  exact List.map_congr_left fun g _ => apply_project u w g

end Display

end GI.LogSquared.Wide.Wire.FactorPlay
end
