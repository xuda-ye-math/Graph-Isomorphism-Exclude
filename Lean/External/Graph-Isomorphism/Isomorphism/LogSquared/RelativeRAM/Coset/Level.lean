module

public import Isomorphism.LogSquared.RelativeRAM.Coset.Static

@[expose] public section

/-! # Supply all instructions at one depth by testing the child width -/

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
variable {v : α → Diagram} {j : ∀ i, Fin (v i).k}

theorem LayerInfo.map (l : LayerInfo Γ v j) (main : GI.CFSG) (s : Static Γ v)
    (big : Large Γ v j) :
    MapData Γ (y := fun i => (v i).x) (fun i => (v i).atLevel (j i)) := by
  have h := l.data
  refine ⟨h.fromRows,h.incidences,h.parent,h.columns,h.tags,h.nodes,?_⟩
  intro β Δ e inc a ha
  let t := fun i => (v (e i)).tag (j (e i)) (a i)
  have f : TagData Δ t := ⟨(h.read s.live s.coord).pull inc,ha⟩
  have k := s.pull inc
  have r : ∀ i, Regular (t i) := fun i => regular (k.installed i) (j (e i)) (a i)
  have test : Screen Δ t := select main k.installed (fun i => j (e i)) a f k.n k.scale
    (l.generators inc a ha)
  apply decide_width f test r k.width
  let g := @Subtype.val β (fun i => ¬ Short (t i))
  have sub : Inclusion Δ (Δ.reindex g) g := ⟨id,fun _ _ => rfl⟩
  have join : Inclusion Γ (Δ.reindex g) (e ∘ g) := ⟨inc.port,fun p i => inc.value p (g i)⟩
  have b := big join (fun i => a (g i)) (ha.reindex g) (f.pull sub) (screen_pull test sub)
    (fun i => i.property)
  exact (Ladder.ready (f.pull sub) (screen_pull test sub) b.1
    ((Num.const _ 0).congr (fun i => (r (g i)).zero.symm)) b.2).toLayout

end GI.LogSquared.Wide.Wire.RelativeCosetPlay
end
