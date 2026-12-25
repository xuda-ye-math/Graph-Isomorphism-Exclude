module

public import Isomorphism.LogSquared.RelativeRAM.Bundle.Generators

@[expose] public section

/-! # Nodes, edges and tags of the active product -/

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
abbrev node (v : Diagram) (j : ℕ) : Board :=
  ⟨v.x,v.n,v.ρ,Name v.k j,inferInstance,v.F.nodes v.ρ j,nameCode⟩

abbrev edge (v : Diagram) (j : ℕ) : Board :=
  ⟨v.x,v.n,v.ρ,Mark v.k j,inferInstance,v.F.edges v.ρ j,markCode⟩

abbrev tag (v : Diagram) (j : ℕ) : Board :=
  ⟨v.x,v.n,v.ρ,Mark v.k j,inferInstance,v.F.tags v.ρ j,markCode⟩

variable {v : α → Diagram}
namespace Raw
variable (h : Raw Γ v)
include h

theorem nodes {j : α → ℕ} (hj : Num Γ j) : Access Γ (fun i => node (v i) (j i)) := by
  refine ⟨h.rows,name_list h.factors.degree h.masks hj,?_,?_⟩
  · intro β Δ e inc x y
    exact same_name (k := fun i => (v (e i)).k) (j := j ∘ e) x y
  intro β Δ e inc x w
  exact (h.pull inc).generators (fun i => (x i).val)
    w

theorem edges {j : α → ℕ} (hj : Num Γ j) : Access Γ (fun i => edge (v i) (j i)) := by
  refine ⟨h.rows,mark_list h.factors.degree h.masks hj,?_,?_⟩
  · intro β Δ e inc x y
    exact same_mark (k := fun i => (v (e i)).k) (j := j ∘ e) x y
  intro β Δ e inc x w
  exact (h.pull inc).generators (fun i => (lower (x i)).val)
    (erase_slot (j := j ∘ e) (h.pull inc).factors.degree x w)

theorem tags {j : α → ℕ} (hj : Num Γ j) : Access Γ (fun i => tag (v i) (j i)) := by
  refine ⟨h.rows,mark_list h.factors.degree h.masks hj,?_,?_⟩
  · intro β Δ e inc x y
    exact same_mark (k := fun i => (v (e i)).k) (j := j ∘ e) x y
  intro β Δ e inc x w
  exact (h.pull inc).generators (fun i => (upper (x i)).val)
    (pair_name (k := fun i => (v (e i)).k) (j := j ∘ e) (a := fun i => (x i).val) w)

theorem edge_motion (j : α → ℕ) : Moves Γ (fun i => edge (v i) (j i)) := by
  intro β Δ e inc g a
  exact mark_move (j := j ∘ e) (h.pull inc).factors g a

end Raw

end GI.LogSquared.Wide.Wire.RelativeBundlePlay
end
