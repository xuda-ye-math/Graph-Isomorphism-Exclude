module

public import Isomorphism.LogSquared.FrameRAM.SummandAssemblyPrimaryEquationCorrections
public import Isomorphism.LogSquared.FrameRAM.SummandAssemblyPrimaryEquationFlag
public import Isomorphism.LogSquared.FrameRAM.GradeRun

@[expose] public section

/-! # Construct a flag by iterated homogeneous linear systems -/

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
open GI.RAM.Quartic.Elimination
namespace Equation
variable {w : Route} {s : Source w} {d : Equation s}
variable (d : Equation s)

theorem room (j : ℕ) :
    (matrix d.b (d.layers j)).length ≤ Elimination.capacity w.p d.n (BasisRAM.axes d.b).tests.length := by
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
variable {w : α → Route} {s : ∀ i, Source (w i)} {d : ∀ i, Equation (s i)}
namespace Read
variable (h : Read Γ d)
include h

theorem actions : Actions Γ (fun i => (d i).motion) (fun i => BasisRAM.axes (d i).b)
    (fun i => (d i).generators) := by
  let m := fun i => (d i).generators.length
  have inc : Inclusion Γ (Γ.bindFin m) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  have k : PermList Γ (fun i => (d i).generators.map ((s i).act (s i).f.ker)) := by
    apply Word.congr h.subgroup
    intro i
    simp only [Equation.subgroup,Pullback.numbered_act]
    rfl
  refine ⟨h.base.prime,h.base.width,h.base.basis,
    Atom.Probe.count (l := fun i => (d i).generators)
      (f := fun i => (s i).act (s i).f.ker) k,?_⟩
  have u := Atom.Probe.entries (l := fun i => (d i).generators)
    (f := fun i => (s i).act (s i).f.ker) k h.source.m
  exact (h.action inc (fun z => ((d z.1).generators.get z.2).val) u).images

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
end Primary
end Assembly

end Summand

end Node

end GI.LogSquared.FrameRAM
end
