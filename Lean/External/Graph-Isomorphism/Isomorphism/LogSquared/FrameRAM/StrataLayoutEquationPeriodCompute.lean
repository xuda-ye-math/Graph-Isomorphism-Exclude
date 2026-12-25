module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutEquationPeriodLift
public import Isomorphism.LogSquared.FrameRAM.StrataLayoutEquationCorrections

@[expose] public section

/-! # Recover the translated coset using the displayed period generators -/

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
namespace Read
variable (h : Read Γ d)
variable (l : ∀ i, List (s i).G) (hl : ∀ i, listGroup (l i) = (d i).periods)
    (hw : PermList Γ (fun i => (l i).map (s i).old))
include h hw

omit h in
theorem periodRows : PermList Γ (fun i => ((d i).periodSeeds (l i) (hl i)).map (d i).periodAction.act) := by
  apply Word.congr hw
  intro i
  simp only [Equation.periodAction,Pullback.numbered_act]
  exact congrArg (Codec.permutation _).list.put
    (Affine.Nonprincipal.member_list _ _ (hl i) (s i).old).symm

theorem periodOffsets : Word Γ (fun i => Affine.rows (BasisRAM.axes (d i).b)
    (((d i).periodSeeds (l i) (hl i)).map (fun x => (d i).f x.val))) := by
  apply Word.congr (h.displacements _ hw)
  intro i
  rw [periodSeeds,Affine.Nonprincipal.member_list]
  rfl

theorem periodWord (v : ∀ i, (d i).V) (hv : Word Γ (fun i => BasisRAM.vector (d i).b (v i))) :
    Word Γ (fun i => Solvable.reply ((s i).old.comp (d i).periods.subtype) (((d i).periodLift (l i) (hl i)) (v i))) := by
  have r := Solvable.Additive.fiber (V := fun i => (d i).V)
    (fun i => BasisRAM.axes (d i).b) (fun i => (d i).periodAction)
    (fun i => ((d i).periodSeeds (l i) (hl i))) (fun i x => (d i).f x.val) h.base.prime h.source.degree
    (periodRows l hl hw) (h.periodOffsets l hl hw) v hv
  apply Word.congr r
  intro i
  simp only [Equation.periodAction,Pullback.numbered_act]
  rfl

theorem restoreWord : Word Γ (fun i => Solvable.reply (s i).old ((d i).restored (l i) (hl i))) := by
  let m := fun i => (s i).seeds.entries.length
  have inc : Inclusion Γ (Γ.bindFin m) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  have z := h.pull inc
  have e := h.change inc (fun x => (s x.1).seeds.entries.get x.2)
    (Atom.Probe.entries (l := fun i => (s i).seeds.entries) (f := fun i => (s i).old)
      h.source.seeds h.source.degree)
  exact Affine.Nonprincipal.corrected (fun i => (s i).old)
    (fun i => (d i).periods) (fun i => (s i).seeds.entries)
    (fun i => (d i).f) (fun i => ((d i).periodLift (l i) (hl i))) h.source.degree h.source.seeds
    (z.periodWord (fun y => l y.1) (fun y => hl y.1) (hw.liftFin m) _ (Elimination.neg_row z.base.prime e)) _ (h.periodWord l hl hw _ h.target)

end Read
end Equation
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
