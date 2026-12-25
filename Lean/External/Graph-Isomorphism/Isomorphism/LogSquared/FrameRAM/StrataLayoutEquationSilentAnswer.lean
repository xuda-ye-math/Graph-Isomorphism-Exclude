module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutEquationTerminal
public import Isomorphism.LogSquared.FrameRAM.StrataLayoutEquationTail
public import Isomorphism.LogSquared.FrameRAM.StrataLayoutEquationSilent
public import Isomorphism.LogSquared.FrameRAM.StrataLayoutEquationCorrections

@[expose] public section

/-! # Quotient out the kernel translations and recover their exact coset for free -/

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

theorem Read.image (a : ∀ i, (d i).silent) :
    Session.Bill Γ s (fun i => 2 * (d i).n)
      (fun i => ((d i).modTranslations (a i)).up.fibre) := by
  have v : Split Γ (fun i => (d i).modTranslations (a i)) :=
    ⟨h,h.displacements _ h.source.kernel⟩
  exact (v.up.terminal (fun i => ((d i).modTranslations (a i)).silent (a i))
    (fun i => (d i).still_up (a i))).widen (fun i =>
      Nat.mul_le_mul_left _ (Slice.less _ _))

theorem Read.silentAnswer (a : ∀ i, (d i).silent) :
    Session.Bill Γ s (fun i => 2 * (d i).n) (fun i => (d i).fibre) := by
  refine (h.image a).bind h.source (D := fun i => (d i).fibre) (n := fun _ => 0)
    (fun i => necessary ((d i).modTranslations (a i))) ?_
  intro β Δ e inc c hc hr z
  exact Session.Bill.free _ ((h.pull inc).tail c hr z).corrected
    (fun i => (d (e i)).tail_correct (c i) (a (e i)) (hc i))
end Equation
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
