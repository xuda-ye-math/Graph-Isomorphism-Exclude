module

public import Isomorphism.LogSquared.RelativeRAM.Coset.Pure

@[expose] public section

/-! # A single original factor list determines the full local membership test -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativeCosetPlay
open GI.LogSquared.Wide.Wire.CosetPlay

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
open GI.LogSquared.Wide.Wire.RelativePowerPlay
open GI.RAM.First.Affine.Chart.Letters

namespace Input
variable (v : Diagram) (j : Fin v.k) (a : (v.F.tags v.ρ j.val).Index)

abbrev slot := Star.Flags.slot (v.F.mark v.ρ a)
abbrev gens := v.F.gens (slot v j a)

theorem inside : listGroup (gens v j a) ≤
    (v.tag j a).σ.stabilizer (v.tag j a).a := v.F.pure_inside v.ρ a

theorem part (r : Real v) :
    (v.tag j a).part = ((v.tag j a).child.action.toPerm.rangeRestrict.comp
      (Subgroup.inclusion (inside v j a))).range := by
  by_cases big : 1 < v.F.width v.ρ a
  · exact congrArg Star.Node.group ((r.standard j a).active big)
  have one := le_antisymm (Nat.le_of_not_gt big) (v.F.width_pos v.ρ a)
  have aux (m : ℕ) (he : m = 1) (A : Subgroup (Perm m)) (s t : Subgroup A) : s = t := by
    subst m
    exact Subsingleton.elim _ _
  exact aux _ one _ _ _

end Input

end GI.LogSquared.Wide.Wire.RelativeCosetPlay
end
