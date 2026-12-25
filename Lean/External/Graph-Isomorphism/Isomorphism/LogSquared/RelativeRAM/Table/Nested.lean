module

public import GIMachine.First.Adjusted.Columns
public import GIMachine.First.Adjusted.Grid
public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Label.Clusters.Clip
public import Isomorphism.LogSquared.RelativeRAM.Table.Marked

@[expose] public section

/-! # Both stabilizer compressions are performed on the actual columns -/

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

open GI.Graph.FirstPlans.Frame.Layers (columns alignOutput)
open GI.Graph.FirstPlans.Frame.Layers.Align (bundle wire_eq output_wire)
open GI.RAM.ShortRead

variable {α : Type} {Γ : Formula.Context α} {s : α → Spot}

namespace Marked
variable (k : Marked Γ s)
include k

theorem extended : Word Γ (fun i => (s i).raw.encode ++ []) :=
  k.raw.congr (fun _ => (List.append_nil _).symm)

theorem nested : Scan.Batch Γ (fun i => columns (s i).K.base (s i).T.action) := by
  have hd := Adjusted.header_word k.extended
  have first := Adjusted.reduced_word
    (fun i => Adjusted.of_scope ((s i).T.scope (s i).D) (s i).T.action) hd
  have mid : Word Γ (fun i =>
      Graph.FirstPlans.Frame.Layers.header ((s i).T.scope (s i).D).base (s i).T.action) :=
    k.size.put.append (k.arity.put.append first)
  exact Adjusted.reduced_word (fun i => Adjusted.of_scope (s i).K (s i).T.action) mid

theorem arena : Arena Γ (fun i => (s i).localGroup) := by
  refine ⟨k.size,?_⟩
  apply Word.congr (First.Direct.Extension.left k.size k.arity k.nested)
  intro i
  dsimp only [Graph.FirstPlans.Frame.Layers.columns]
  erw [List.map_map]
  rfl

theorem coordinates : Coordinates Γ (fun i => (s i).localGroup) :=
  ⟨k.data.source.head⟩

end Marked

end GI.LogSquared.Wide.Wire.RelativeRun
end
