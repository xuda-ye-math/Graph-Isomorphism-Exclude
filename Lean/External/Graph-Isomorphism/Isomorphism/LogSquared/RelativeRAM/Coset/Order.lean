module

public import Isomorphism.LogSquared.RelativeRAM.Power.Generators

@[expose] public section

/-! # Represent quotient points by the last occurrences in the actual listing -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativeCosetPlay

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

structure Domain where
  G : Type
  group : Group G
  n : ℕ
  act : G →* Perm n
  D : Star.Listing G
  S : Star.Node G

attribute [instance] Domain.group

namespace Domain
variable (d : Domain)
abbrev size := (d.S.points d.D).length
abbrev row := Fin d.size
abbrev values := d.D.elements
abbrev label (x : d.G) := d.S.point d.D x⁻¹
abbrev reps := Last.keep d.label d.values

theorem equivalent (x y : d.G) : d.label x = d.label y ↔ x⁻¹*y ∈ d.S.group := by
  rw [label,label,Star.Node.point_eq,inv_inv]

theorem ordered : d.reps.map d.label = List.finRange d.size := by
  let := d.S.test
  rw [reps,Last.map]
  have he : d.values.map d.label =
      (d.values.map (QuotientGroup.mk (s := d.S.group))).map (d.S.number d.D) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro x _
    simp only [label,Star.Node.point,inv_inv,Function.comp_apply]
  rw [he,List.dedup_map_of_injective (d.S.number d.D).injective]
  change (d.S.points d.D).map (d.S.number d.D) = _
  rw [← indexed_values]
  exact (List.map_congr_left (fun i _ => (d.S.number d.D).apply_symm_apply i)).trans
    (List.map_id _)

theorem length : d.reps.length = d.size := by
  simpa only [List.length_map,List.length_finRange] using congrArg List.length d.ordered

abbrev rep (i : d.row) := d.reps.get (Fin.cast d.length.symm i)

theorem read (i : d.row) : d.label (d.rep i) = i := by
  have h := congrArg (fun l : List d.row => l[i.val]?) d.ordered
  rw [List.getElem?_map,List.getElem?_eq_getElem (show i.val < d.reps.length by rw [d.length]; exact i.isLt),
    Option.map_some,List.getElem?_eq_getElem (by simpa only [List.length_finRange] using i.isLt),
    List.getElem_finRange] at h
  exact Option.some.inj h

end Domain

end GI.LogSquared.Wide.Wire.RelativeCosetPlay
end
