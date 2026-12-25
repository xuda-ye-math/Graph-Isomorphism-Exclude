module

public import GIMachine.Quartic.Affine.Height.Enumerate.Forward
public import Isomorphism.LogSquared.FactorRAM.Seed

@[expose] public section

/-! # The ordered presentation for exposing a lifted component -/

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

def input : Atom.View where
  G := w.K
  X := Fin s
  eqG := (u.domain.restrict w.K).faithful.decidableEq
  D := u.domain.restrict w.K
  n := s
  e := Equiv.refl _
  order := List.map_id _

theorem act : (input u w).act = u.upperBase.action.comp w.K.subtype :=
  congrArg (fun a => a.comp w.K.subtype) (Seed.upperAct u)

theorem high : w.groupGens.map (input u w).act = w.gens.map u.upperBase.action := by
  rw [act]
  exact Seed.groupMap u w

theorem low : w.groupLow.map (input u w).act = u.factor.lower.map u.base.action := by
  erw [act,← Seed.lowerMap,Joint.Section.Seed.groupLow,List.map_map]
  change (inside u.project.ker u.relations u.kernel_generated).map
    (u.upperBase.action ∘ u.project.ker.subtype) = _
  rw [← List.map_map,inside_map]

abbrev terminal := Enumerate.view (Factors.exposed w)

end Display

end GI.LogSquared.Wide.Wire.FactorPlay
end
