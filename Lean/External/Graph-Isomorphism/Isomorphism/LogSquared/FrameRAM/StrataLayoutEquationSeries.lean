module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutEquationMatrices
public import Isomorphism.LogSquared.FrameRAM.StrataLayoutEquationService

@[expose] public section

/-! # A composition series for the full linear part -/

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
variable {s : Session} (d : Equation s) (j : ℕ) (c : GeneratorCoset s.G)

abbrev spanAt (j : ℕ) := d.moves.term j
theorem full : d.spanAt d.n = ⊤ := d.moves.top
theorem first_span : d.spanAt 0 = ⊥ := rfl
theorem le_next : d.spanAt j ≤ d.spanAt (j+1) := d.moves.nested j
theorem keeps : d.ρ.Stable (d.spanAt j) := (d.keeps_iff _).mp (d.moves.series j).kept
def chief : d.Slice where
  U := d.spanAt j
  stable := d.keeps j
  rows := (d.moves.series j).rows
  spans := (d.moves.series j).spans

theorem above_full : (d.chief d.n).up.fibre = Set.univ := by
  apply Set.eq_univ_of_forall
  intro g
  apply ((d.chief d.n).up_iff g).mpr
  exact d.full.ge (Submodule.mem_top)

theorem above_bottom : (d.chief 0).up.fibre = d.fibre := by
  ext g
  rw [Slice.up_iff]
  change d.f g - d.y ∈ (⊥ : Submodule (ZMod s.p) d.V) ↔ d.f g = d.y
  rw [Submodule.mem_bot,sub_eq_zero]

variable {α : Type} {Γ : Formula.Context α} {s : α → Session} {d : ∀ i, Equation (s i)}
variable (h : Read Γ d)
include h

theorem Read.chief {j : α → ℕ} (hj : Num Γ j) :
    Split Γ (s := s) (d := d) (fun i => (d i).chief (j i)) :=
  ⟨h,(h.moves.series hj).rows⟩
end Equation
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
