module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutEquationPeriodRead
public import Isomorphism.LogSquared.FrameRAM.StrataLayoutEquationPeriodTail
public import Isomorphism.LogSquared.FrameRAM.StrataLayoutEquationPeriodCompute
public import Isomorphism.LogSquared.FrameRAM.StrataLayoutEquationSilentAnswer

@[expose] public section

/-! # Complete a principal quotient answer by period corrections -/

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
variable {α : Type} {Γ : Formula.Context α} {s : α → Session} {d : ∀ i, Equation (s i)}
variable (h : Read Γ d)
include h

theorem Read.restore (a : ∀ i, (d i).Central) (l : ∀ i, List (s i).G)
    (e : ∀ i, listGroup (l i) = (d i).periods)
    (u : Session.Bill Γ s (fun i => 2 * (d i).n)
      (fun i => ((d i).trim (l i) (e i)).up.fibre)) :
    Session.Bill Γ s (fun i => 2 * (d i).n) (fun i => (d i).fibre) := by
  refine u.bind h.source (D := fun i => (d i).fibre) (n := fun _ => 0)
    (fun i => necessary ((d i).trim (l i) (e i))) ?_
  intro β Δ f inc c hc hr z
  have r := (h.pull inc).tail c hr z
  obtain ⟨p,b,w⟩ := r.periods (fun i => (d (f i)).tail_central (c i) (a (f i)))
  exact Session.Bill.free _ (r.restoreWord p b w)
    (fun i => (d (f i)).assemble (c i) (l (f i)) (e (f i)) (hc i) (p i) (b i))
end Equation
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
