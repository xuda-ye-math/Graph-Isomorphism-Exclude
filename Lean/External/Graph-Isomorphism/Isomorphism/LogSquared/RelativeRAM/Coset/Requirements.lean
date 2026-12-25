module

public import Isomorphism.LogSquared.RelativeRAM.Coset.Level

@[expose] public section

/-! # Data still needed from the factor and refinement constructors -/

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

structure DiagramData (Γ : Formula.Context α) (v : α → Diagram) : Prop where
  degree : Num Γ (fun i => (v i).k)
  count : Num Γ (fun i => (v i).count 0)
  parent : LabelScheme.Parents Γ (fun i => ((v i).F.bottom (v i).ρ).parent)
  layer : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ j : ∀ i, Fin (v (e i)).k, Num Δ (fun i => (j i).val) →
      LayerInfo Δ (fun i => v (e i)) j

def Refinements (Γ : Formula.Context α) (v : α → Diagram) : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ j : ∀ i, Fin (v (e i)).k, Num Δ (fun i => (j i).val) →
      LayerInfo Δ (fun i => v (e i)) j → Large Δ (fun i => v (e i)) j

theorem indexed {v : α → Diagram} (main : GI.CFSG) (s : Static Γ v) (d : DiagramData Γ v)
    (r : Refinements Γ v) : Indexed Γ v := by
  refine ⟨s.live,s.coord,s.n,d.degree,d.count,d.parent,?_⟩
  intro β Δ e inc j hj
  have u := d.layer inc j hj
  exact u.map main (s.pull inc) (r inc j hj u)

end GI.LogSquared.Wide.Wire.RelativeCosetPlay
end
