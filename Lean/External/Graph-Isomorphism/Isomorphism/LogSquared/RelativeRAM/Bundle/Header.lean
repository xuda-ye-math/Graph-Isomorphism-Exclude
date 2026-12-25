module

public import Isomorphism.LogSquared.RelativeRAM.Bundle.Move

@[expose] public section

/-! # Columns for the induced orbit action on all original generators -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativeBundlePlay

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
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Star.Flags
variable {b : α → Board}

theorem Access.header_word (h : Access Γ b) (m : Moves Γ b) :
    Word Γ (fun i => header (b i).x.D.base (b i).P.tableAction) := by
  let R := fun i => (b i).x.D.base
  let xs := fun i => (R i).gens
  have w : Scan.Batch Γ (fun i => columns (R i) (b i).ρ) := h.action.columns
  have a : PermList Γ (fun i => (xs i).map (R i).action) := by
    apply Word.congr (First.Direct.Extension.left h.action.size h.action.degree w)
    intro i
    simp only [GI.Graph.FirstPlans.Frame.Layers.columns,List.map_map]
    rfl
  apply h.action.size.put.append
  apply h.count.put.append
  apply First.Direct.Extension.paired xs (fun i => (R i).action)
    (fun i => (b i).P.tableAction.toPerm) h.action.size h.count a
  have hn := Atom.Probe.count (l := xs) (f := fun i => ⇑(R i).action) a
  let n := fun i => (xs i).length
  apply Atom.Probe.mapTables _ hn
  exact (h.lift n).column (m.lift n) (fun i => (xs i.1).get i.2)
    (Atom.Probe.entries (l := xs) (f := fun i => ⇑(R i).action) a h.action.size)

end GI.LogSquared.Wide.Wire.RelativeBundlePlay
end
