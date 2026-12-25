module

public import Isomorphism.LogSquared.RelativeRAM.Coset.Geometry

@[expose] public section

/-! # Separate static factor lists from the large-width chain obligation -/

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

structure Static (Γ : Formula.Context α) (v : α → Diagram) : Prop where
  live : Physical Γ (fun i => (v i).x.X)
  coord : Coordinates Γ (fun i => (v i).x)
  n : Num Γ (fun i => (v i).n)
  scale : Num Γ (fun i => (v i).scale)
  width : Num Γ (fun i => Wide.width (v i).x.X.d (v i).x.X.w)
  installed : ∀ i, Real (v i)

theorem Static.pull (s : Static Γ v) {β : Type} {Δ : Formula.Context β} {e : β → α}
    (inc : Inclusion Γ Δ e) : Static Δ (fun i => v (e i)) :=
  ⟨s.live.pull inc,s.coord.pull inc,s.n.weaken inc,s.scale.weaken inc,
    s.width.weaken inc,fun i => s.installed (e i)⟩

structure LayerInfo (Γ : Formula.Context α) (v : α → Diagram)
    (j : ∀ i, Fin (v i).k) : Prop where
  data : Geometry Γ (x := fun i => (v i).x) (fun i => (v i).atLevel (j i))
  generators : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ a : ∀ i, ((v (e i)).F.tags (v (e i)).ρ (j (e i)).val).Index, Num Δ (fun i => (a i).val) →
      PermList Δ (fun i => (Input.gens (v (e i)) (j (e i)) (a i)).map (v (e i)).x.D.base.action)

def Large (Γ : Formula.Context α) (v : α → Diagram) (j : ∀ i, Fin (v i).k) : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ a : ∀ i, ((v (e i)).F.tags (v (e i)).ρ (j (e i)).val).Index,
      Num Δ (fun i => (a i).val) →
    let t := fun i => (v (e i)).tag (j (e i)) (a i)
    TagData Δ t → Screen Δ t → (∀ i, ¬ Short (t i)) →
      Readable Δ (fun i => leaf (t i)) ∧ Ladder.Access Δ t

end GI.LogSquared.Wide.Wire.RelativeCosetPlay
end
