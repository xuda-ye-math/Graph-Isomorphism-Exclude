module

public import Isomorphism.LogSquared.RelativeRAM.Bundle.Ends

@[expose] public section

/-! # The three projections and the edge action of each layer -/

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
variable {v : α → Diagram}
namespace Raw
variable (h : Raw Γ v)
include h

theorem geometry (j : ∀ i, Fin (v i).k) (hj : Num Γ (fun i => (j i).val)) :
    RelativeCosetPlay.Geometry Γ (x := fun i => (v i).x) (fun i => (v i).atLevel (j i)) := by
  have e := h.edges hj
  have b := h.nodes hj
  have t := h.tags hj
  have u := h.nodes (hj.add (Num.const _ 1))
  refine ⟨b.count,e.count,?_,e.header_word (h.edge_motion (fun i => (j i).val)),?_,?_⟩
  · apply e.project (Y := fun i => Name (v i).k (j i).val)
      (Q := fun i => (v i).F.nodes (v i).ρ (j i).val) (key := fun _ => nameCode)
      b (fun i => (v i).F.down (v i).ρ (j i).isLt)
    intro β Δ f inc a
    exact erase_slot (j := fun i => (j (f i)).val) (h.pull inc).factors.degree a
  · apply t.count.put.append
    apply e.project (Y := fun i => Mark (v i).k (j i).val)
      (Q := fun i => (v i).F.tags (v i).ρ (j i).val) (key := fun _ => markCode)
      t (fun i => (v i).F.middle (v i).ρ (j i).val)
    intro β Δ f inc a w
    exact w
  apply u.count.put.append
  apply t.project (Y := fun i => Name (v i).k ((j i).val+1))
    (Q := fun i => (v i).F.nodes (v i).ρ ((j i).val+1)) (key := fun _ => nameCode)
    u (fun i => (v i).F.lift (v i).ρ (j i).val)
  intro β Δ f inc a w
  exact pair_name (k := fun i => (v (f i)).k) (j := fun i => (j (f i)).val)
    (a := fun i => (a i).val) w

end Raw

end GI.LogSquared.Wide.Wire.RelativeBundlePlay
end
