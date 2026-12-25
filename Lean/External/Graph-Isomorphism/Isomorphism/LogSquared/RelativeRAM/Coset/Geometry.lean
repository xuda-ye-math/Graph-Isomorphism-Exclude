module

public import Isomorphism.LogSquared.RelativeRAM.Coset.Decide

@[expose] public section

/-! # Read the action of a layer with a blank cell table -/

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

variable {x : α → Fiber} {u : ∀ i, Hop (x i)}

structure Geometry (Γ : Formula.Context α) {x : α → Fiber} (u : ∀ i, Hop (x i)) : Prop where
  fromRows : Num Γ (fun i => (u i).l)
  incidences : Num Γ (fun i => (u i).n)
  parent : LabelScheme.Parents Γ (fun i => (u i).q.parent)
  columns : Word Γ (fun i => header (x i).D.base (u i).ρ)
  tags : Word Γ (fun i => legend (u i).p)
  nodes : Word Γ (fun i => legend (u i).r)

theorem blank_grid (n : α → ℕ) (hn : Num Γ n) (y : α → Fiber) :
    Word Γ (fun i => Focus.grid (y i).D.base (k := n i) (fun _ _ => none)) := by
  apply Focus.grid_word (R := fun i => (y i).D.base) (M := fun _ _ _ => none) hn
  exact Word.bit _ false

theorem Geometry.read (h : Geometry Γ u) (wire : Physical Γ (fun i => (x i).X))
    (k : Coordinates Γ x) :
    Fields Γ (fun i => (u i).blank.toLevel) := by
  refine ⟨wire,k,?_,h.tags⟩
  exact with_header (y := x) (ρ := fun i => (u i).ρ) (M := fun _ _ _ => none) h.columns
    (blank_grid _ h.incidences x)

end GI.LogSquared.Wide.Wire.RelativeCosetPlay
end
