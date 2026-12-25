module

public import Isomorphism.LogSquared.FrameRAM.SummandAssemblyPrimaryRowsData

@[expose] public section

/-! # All scalar subspace comparisons including dimension zero -/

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
open scoped GI.LogSquared.Positions.Mixed.Stack
open Double.Base
namespace Rows
variable {w : α → Route} {s : ∀ i, Source (w i)} {d : ∀ i, Equation (s i)}
  {r : ∀ i, Rows (d i)}
attribute [local instance] Equation.finite Node.restrict Node.tower Node.coeffAlg Node.coeffTower Node.oppTower
namespace Read
variable (h : Read Γ r)
include h

theorem nonzero (k : Endpoints Γ w) (a : ∀ i, (d i).silent)
    (hn : ∀ i, (d i).n ≠ 0) : Answer Γ s (fun i => (r i).hit) := by
  have t := h.rectangle
  obtain ⟨v,hv,j⟩ := k (Δ := Γ) (e := id) ⟨id,fun _ _ => rfl⟩
    (fun i => (r i).piece) (fun i => (r i).scalar (a i))
    t (t.algebra (fun i => (r i).detects (hn i)))
  exact ⟨v,hv,fun i => (j i).trans (r i).answer⟩

theorem empty (hn : ∀ i, (d i).n = 0) : Answer Γ s (fun i => (r i).hit) := by
  let v := fun i => (s i).initial ((r i).vacant (hn i))
  exact ⟨fun i => (v i).answer,(Word.bit Γ true).append
    (Word.append h.data.source.src (neutralImage (fun i => (s i).old) h.data.source.m)),
    fun i => (v i).sound⟩

end Read

theorem simple : SimpleService := by
  intro β Δ v t f x k z a
  let P := fun i => (f i).n = 0
  apply Answer.split (P := P) (bit_eq_num z.data.base.size (Num.const Δ 0))
  · have inc : Inclusion Δ (Δ.reindex (@Subtype.val _ P)) Subtype.val := ⟨id,fun _ _ => rfl⟩
    exact (z.pull inc).empty (fun i => i.property)
  have inc : Inclusion Δ (Δ.reindex (@Subtype.val _ (fun i => ¬ P i))) Subtype.val :=
    ⟨id,fun _ _ => rfl⟩
  exact (z.pull inc).nonzero (k.pull inc) (fun i => a i.val) (fun i => i.property)

end Rows
end Primary
end Assembly

end Summand

end Node

end GI.LogSquared.FrameRAM
end
