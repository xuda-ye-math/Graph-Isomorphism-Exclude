module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutEquationSlice

@[expose] public section

/-! # Compute the quotient equation and its linear maps -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM.ListedPair.Strata

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Faithful GI.FiniteAlgebra.Transport GI.Position GI.Position.Batches
open scoped _root_.Classical

open GI.LogSquared.Models GI.RAM.First.Affine.Chart
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.RAM.First.Quartic.LabelScheme GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open Node
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.QuarticProjection GI.RAM.First.Quartic.Inflation
open GI.LogSquared.Wide.Wire.CoordinatePlay
open GI.RAM.Quartic
open Node.Local Node.Local.Tape GI.RAM.Auxiliary.SingleExponential.Double
open Cascade Cascade.Dual GI.LogSquared.Positions DualAxis FrameTree FrameTree.Levels
open GI.Service
attribute [local instance] Node.restrict Node.tower Node.coeffAlg Node.coeffTower Node.oppTower Node.eqH
namespace Layout
open GI.RAM.Auxiliary.SingleExponential
open GI.FiniteAlgebra.Dispatch GI.Position.Batches.Mixed
open GI.FiniteAlgebra Module
open GI.Vector.Homogeneous.Split.Atoms
open GI.Quartic.Large.Linear.Jobs.VectorRAM.Core.Visible
open GI.LogSquared.CoreRAM Subgroup GI.LogSquared.Wide.Wire GI.RadicalFree
open GI.Auxiliary.SingleExponential.Linearization GI.Auxiliary.Common
open Blocks.Sections Double.Base GI.RAM.Auxiliary.SingleExponential.BasisRAM
namespace Equation
variable {α : Type} {Γ : Formula.Context α}
variable {s : α → Session} {d : ∀ i, Equation (s i)}

structure Split (Γ : Formula.Context α) {s : α → Session}
    {d : ∀ i, Equation (s i)} (c : ∀ i, Slice (d i)) : Prop where
  data : Read Γ d
  rows : Word Γ (fun i => matrix (d i).b (c i).rows)

variable {c : ∀ i, Slice (d i)}
namespace Split
variable (h : Split Γ c)
include h

theorem pull {β : Type} {Δ : Formula.Context β} {e : β → α} (inc : Inclusion Γ Δ e) :
    Split Δ (s := fun i => s (e i)) (d := fun i => d (e i)) (fun i => c (e i)) :=
  ⟨h.data.pull inc,h.rows.weaken inc⟩

theorem projection : BasisRAM.Map Γ (fun i => (d i).b) (fun i => (c i).basis)
    (fun i => (c i).U.mkQ) :=
  FactorSpace.projection h.data.base _ (fun i => (c i).spans) h.rows

theorem sectionMap : BasisRAM.Map Γ (fun i => (c i).basis) (fun i => (d i).b)
    (fun i => (c i).rep) :=
  FactorSpace.embedding h.data.base _ (fun i => (c i).spans) h.rows

theorem up : Read Γ (fun i => (c i).up) := by
  refine ⟨h.data.source,h.projection.target,h.projection.apply _ h.data.target,?_,?_⟩
  · intro β Δ e inc g hg
    have z := h.pull inc
    have u := (z.sectionMap.thenMap (h.data.action inc g hg)).thenMap z.projection
    refine ⟨u.source,u.target,u.images.congr ?_⟩
    intro i
    rw [(c (e i)).action]
    rfl
  intro β Δ e inc g hg
  exact (h.pull inc).projection.apply _ (h.data.change inc g hg)

end Split
end Equation
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
