module

public import Isomorphism.LogSquared.FrameRAM.SummandAssemblyPrimaryRowsDifference

@[expose] public section

/-! # Solve the residual subspace condition without a new recursion on positions -/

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
open GI.Auxiliary.SingleExponential.Linearization GI.Auxiliary.Common
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open Blocks.Sections GI.RAM.Auxiliary.SingleExponential.BasisRAM
namespace Rows
variable {w : α → Route} {s : ∀ i, Source (w i)} {d : ∀ i, Equation (s i)}
  {r : ∀ i, Rows (d i)}
namespace Read
variable (v : Read Γ r)
include v

theorem conjugate (g : ∀ i, (s i).G) (hg : Scan.Table Γ (fun i => (s i).old (g i))) :
    BasisRAM.Map Γ (fun i => Operators.basis (d i).b) (fun i => Operators.basis (d i).b)
      (fun i => (d i).ρ.onEnd.act (g i)) := by
  have inc : Inclusion Γ Γ id := ⟨id,fun _ _ => rfl⟩
  have e : Scan.Table Γ (fun i => (s i).old (g i)⁻¹) :=
    Word.congr (hg.inv v.data.source.m) fun i => by simp only [map_inv]
  exact Operators.sandwich (v.data.action inc g hg) (v.data.action inc (fun i => (g i)⁻¹) e)

variable {u : ∀ i, (d i).Slice} (z : Equation.Split Γ u)
include z

theorem point : Equation.Read Γ (fun i => (r i).point (u i)) := by
  have p := v.data.base
  have x := Operators.projection p v.xs z.rows
  have y := Operators.projection p v.ys z.rows
  refine ⟨v.data.source,p.linear p,Elimination.sub_row p.prime y x,?_,?_⟩
  · intro β Δ e inc g hg
    exact (v.pull inc).conjugate g hg
  intro β Δ e inc g hg
  have t := x.weaken inc
  exact Elimination.sub_row (p.prime.weaken inc) (((v.pull inc).conjugate g hg).apply _ t) t

theorem solveFixed (k : Endpoints Γ w) (hp : ∀ i, IsPGroup (w i).p (w i).forth.ker)
    (h : ∀ i, (r i).Fixed (u i)) : Answer Γ s (fun i => (r i).hit) := by
  have t := (BasisRAM.Map.identity v.data.base).slice _ z.rows _ v.xs
  have m : Equation.Split Γ (fun i => (r i).ambiguity (u i) (h i)) :=
    ⟨v.point z,Operators.constraints v.data.base (Elimination.append_rows v.xs z.rows) t⟩
  exact (m.up.solve k (fun i => (s i).primary (hp i))).change
    (fun i => (r i).difference_eq (u i) (h i))

theorem solveEdges (k : Endpoints Γ w) (hp : ∀ i, IsPGroup (w i).p (w i).forth.ker)
    (a : Answer Γ s (fun i => (r i).edges (u i))) : Answer Γ s (fun i => (r i).hit) := by
  apply a.bind v.data.source (fun i => (r i).project (u i))
  intro β Δ e inc c hc hr t
  have b := (v.pull inc).tail c hr t
  have y := carry c hr t (z.pull inc)
  exact (b.solveFixed y (k.pull inc) (fun i => hp (e i))
    (fun i => (r (e i)).after_edges (u (e i)) (c i) (hc i))).change
    (fun i => (r (e i)).tail_eq (c i))
end Read
end Rows
end Primary
end Assembly

end Summand

end Node

end GI.LogSquared.FrameRAM
end
