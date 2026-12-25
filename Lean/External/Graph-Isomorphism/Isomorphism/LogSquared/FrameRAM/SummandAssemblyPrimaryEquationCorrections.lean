module

public import Isomorphism.LogSquared.FrameRAM.SummandAssemblyPrimaryEquationImage
public import Isomorphism.LogSquared.FrameRAM.SummandAssemblyPrimaryEquationLift
public import GIMachine.Quartic.Affine.Nonprincipal.Fiber

@[expose] public section

/-! # Price the additive kernel and every displacement correction -/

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

theorem lift (v : ∀ i, (d i).V) (hv : Word Γ (fun i => vector (d i).b (v i))) :
    Word Γ (fun i => Solvable.reply ((s i).act (s i).f.ker) ((d i).lift (v i))) := by
  have r := Solvable.Additive.fiber (V := fun i => (d i).V)
    (fun i => BasisRAM.axes (d i).b) (fun i => (d i).subgroup)
    (fun i => (d i).generators) (fun i x => (d i).f x.val) h.base.prime h.source.m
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
      h.source.src h.source.m)
  exact Affine.Nonprincipal.corrected (fun i => (s i).old)
    (fun i => (s i).f.ker) (fun i => (s i).seeds.entries)
    (fun i => (d i).f) (fun i => (d i).lift) h.source.m h.source.src
    (z.lift _ (Elimination.neg_row z.base.prime e)) _ (h.lift _ h.target)

end Read
end Equation
end Primary
end Assembly

end Summand

end Node

end GI.LogSquared.FrameRAM
end
