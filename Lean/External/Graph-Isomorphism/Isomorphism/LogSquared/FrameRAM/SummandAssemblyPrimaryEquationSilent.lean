module

public import Isomorphism.LogSquared.FrameRAM.SummandAssemblyPrimaryEquationTail

@[expose] public section

/-! # Solve each affine layer with trivial kernel on its linear part -/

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

theorem moved (t : ∀ i, (s i).G)
    (ht : Scan.Table Γ (fun i => (s i).old (t i))) :
    Word Γ (fun i => vector (d i).b ((d i).moved (t i))) := by
  have inc : Inclusion Γ Γ id := ⟨id, fun _ _ => rfl⟩
  have v : Scan.Table Γ (fun i => (s i).old (t i)⁻¹) :=
    Word.congr (ht.inv h.source.m) fun i => by simp only [map_inv]
  have x := (h.action inc (fun i => (t i)⁻¹) v).apply _ h.target
  have y := h.change inc (fun i => (t i)⁻¹) v
  exact (Elimination.sub_row h.base.prime x (Elimination.neg_row h.base.prime y)).congr
    fun _ => by rw [sub_neg_eq_add]; rfl

theorem tail (c : ∀ i, GeneratorCoset (s i).G)
    (hr : Scan.Table Γ (fun i => (s i).old (c i).rep))
    (u : Primary.Shown Γ (fun i => (s i).tail (c i))) :
    Read Γ (fun i => (d i).tail (c i)) := by
  refine ⟨u,h.base,h.moved _ hr,?_,?_⟩
  · intro β Δ e inc g hg
    exact h.action inc (fun i => (g i : Tail.group (c (e i))).val) hg
  intro β Δ e inc g hg
  exact h.change inc (fun i => (g i : Tail.group (c (e i))).val) hg

theorem silentAnswer (k : Endpoints Γ w) (a : ∀ i, (d i).silent) :
    Answer Γ s (fun i => (d i).fibre) := by
  apply (h.image k a).bind h.source (fun i => necessary ((d i).modTranslations (a i)))
  intro β Δ e inc c hc hr z
  exact ⟨_,((h.pull inc).tail c hr z).corrected,
    fun i => (d (e i)).tail_correct (c i) (a (e i)) (hc i)⟩

end Read
end Equation
end Primary
end Assembly

end Summand

end Node

end GI.LogSquared.FrameRAM
end
