module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutEquationActionLists
public import Isomorphism.LogSquared.FrameRAM.StrataLayoutEquationCorrections
public import Isomorphism.LogSquared.FrameRAM.StrataLayoutEquationFlag
public import Isomorphism.LogSquared.FrameRAM.GradeRun

@[expose] public section

/-! # Read the successive fixed spaces of the represented kernel -/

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
open GI.RAM.Quartic.Elimination
namespace Equation
variable {α : Type} {Γ : Formula.Context α}
variable {s : Session} {d : Equation s}
variable (d : Equation s)

theorem room (j : ℕ) :
    (matrix d.b (d.layers j)).length ≤ Elimination.capacity s.p d.n (BasisRAM.axes d.b).tests.length := by
  have u : (d.layers j).length ≤ d.n := by
    cases j with
    | zero => exact Nat.zero_le _
    | succ j =>
      rw [layers,addFixed,fixedRows_length]
      simp [BasisRAM.axes,Coordinates.fromBasis]
  exact (rows_length _ _).trans
    (Nat.add_le_add (Nat.add_le_add_right u _) (Nat.mul_le_mul_right _ u))

end Equation

namespace Equation
variable {α : Type} {Γ : Formula.Context α}
variable {s : α → Session} {d : ∀ i, Equation (s i)}
namespace Read
variable (h : Read Γ d)
include h

theorem actions : Actions Γ (fun i => (d i).motion) (fun i => BasisRAM.axes (d i).b)
    (fun i => (d i).generators) := by
  have k : PermList Γ (fun i => (d i).generators.map ((s i).old.comp (s i).f.ker.subtype)) := by
    apply Word.congr h.source.kernel
    intro i
    exact congrArg (Codec.permutation (s i).a.degree).list.put
      (Affine.Nonprincipal.member_list _ _ (s i).exact_rows (s i).old).symm
  exact listActions (fun i => (d i).ρ) (fun i => (s i).f.ker.subtype)
    (fun i => (d i).generators) (fun i => (s i).old) h.base h.source.degree k h.action

theorem level {j : α → ℕ} (hj : Num Γ j) :
    Word Γ (fun i => matrix (d i).b ((d i).layers (j i))) := by
  let v := fun i k => matrix (d i).b ((d i).layers k)
  let Δ := (Γ.reindex (@Prod.fst α ℕ)).adjoin (fun z => v z.1 z.2)
  have inc : Inclusion Γ Δ Prod.fst := ⟨some,fun _ _ => rfl⟩
  exact Word.iterate (v := v) (Word.const _ (Codec.nat.list.list.put [])) hj
    ((h.pull inc).actions.fixed (fun z => (d z.1).layers z.2) (Word.input Δ none))
    (Elimination.capacity_num h.base.prime h.base.size h.base.width)
    (fun i k _ => (d i).room k)

theorem layer {j : α → ℕ} (hj : Num Γ j) :
    Split Γ (fun i => (d i).layer (j i)) := ⟨h,h.level hj⟩
end Read
end Equation
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
