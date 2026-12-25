module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutEquationLift
public import Isomorphism.LogSquared.FrameRAM.StrataLayoutEquationImage

@[expose] public section

/-! # Compute the translation lifts and corrected generators -/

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
include h

theorem subgroup : PermList Γ (fun i => (d i).generators.map (d i).subgroup.act) := by
  apply Word.congr h.source.kernel
  intro i
  simp only [Equation.subgroup,Pullback.numbered_act]
  exact congrArg (Codec.permutation _).list.put
    (Affine.Nonprincipal.member_list _ _ (s i).exact_rows (s i).old).symm

theorem offsets : Word Γ (fun i => Affine.rows (BasisRAM.axes (d i).b)
    ((d i).generators.map (fun x => (d i).f x.val))) := by
  apply Word.congr (h.displacements _ h.source.kernel)
  intro i
  rw [generators,Affine.Nonprincipal.member_list]
  rfl

theorem lift (v : ∀ i, (d i).V) (hv : Word Γ (fun i => BasisRAM.vector (d i).b (v i))) :
    Word Γ (fun i => Solvable.reply ((s i).old.comp (s i).f.ker.subtype) ((d i).lift (v i))) := by
  have r := Solvable.Additive.fiber (V := fun i => (d i).V)
    (fun i => BasisRAM.axes (d i).b) (fun i => (d i).subgroup)
    (fun i => (d i).generators) (fun i x => (d i).f x.val) h.base.prime h.source.degree
    h.subgroup h.offsets v hv
  apply Word.congr r
  intro i
  simp only [Equation.subgroup,Pullback.numbered_act]
  rfl

theorem corrected : Word Γ (fun i => Solvable.reply (s i).old (d i).corrected) := by
  let m := fun i => (s i).seeds.entries.length
  have inc : Inclusion Γ (Γ.bindFin m) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  have z := h.pull inc
  have e := h.change inc (fun x => (s x.1).seeds.entries.get x.2)
    (Atom.Probe.entries (l := fun i => (s i).seeds.entries) (f := fun i => (s i).old)
      h.source.seeds h.source.degree)
  exact Affine.Nonprincipal.corrected (fun i => (s i).old)
    (fun i => (s i).f.ker) (fun i => (s i).seeds.entries)
    (fun i => (d i).f) (fun i => (d i).lift) h.source.degree h.source.seeds
    (z.lift _ (Elimination.neg_row z.base.prime e)) _ (h.lift _ h.target)

end Read
end Equation
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
