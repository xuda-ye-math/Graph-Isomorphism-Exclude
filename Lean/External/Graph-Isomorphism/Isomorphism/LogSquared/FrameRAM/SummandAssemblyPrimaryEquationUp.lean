module

public import Isomorphism.LogSquared.FrameRAM.SummandAssemblyPrimaryEquationSlice

@[expose] public section

/-! # Read the quotient action via a computed section -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open GI.RAM.First.Quartic.LabelScheme
open scoped _root_.Classical
open GI.LogSquared.Models GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open GI.Vector.Homogeneous.Split.Atoms
open GI.Quartic.Large.Linear.Jobs.VectorRAM.Core.Visible
open GI.LogSquared.CoreRAM Subgroup
namespace Summand
open GI.LogSquared.Wide.Wire GI.RAM.ShortRead GI.RadicalFree
namespace Assembly
open GI.RAM.Auxiliary.SingleExponential GI.Service
namespace Primary
open GI.Auxiliary.SingleExponential.Linearization
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open Blocks.Sections Double.Base GI.RAM.Auxiliary.SingleExponential.BasisRAM
namespace Equation
variable {w : α → Route} {s : ∀ i, Source (w i)} {d : ∀ i, Equation (s i)}

structure Split (Γ : Formula.Context α) {w : α → Route} {s : ∀ i, Source (w i)}
    {d : ∀ i, Equation (s i)} (c : ∀ i, Slice (d i)) : Prop where
  data : Read Γ d
  rows : Word Γ (fun i => matrix (d i).b (c i).rows)

variable {c : ∀ i, Slice (d i)}
namespace Split
variable (h : Split Γ c)
include h

theorem pull {β : Type} {Δ : Formula.Context β} {e : β → α} (inc : Inclusion Γ Δ e) :
    Split Δ (w := w ∘ e) (s := fun i => s (e i)) (d := fun i => d (e i)) (fun i => c (e i)) :=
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
end Primary
end Assembly

end Summand

end Node

end GI.LogSquared.FrameRAM
end
