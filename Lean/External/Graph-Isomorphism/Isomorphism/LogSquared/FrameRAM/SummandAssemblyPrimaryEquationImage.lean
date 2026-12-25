module

public import Isomorphism.LogSquared.FrameRAM.SummandAssemblyPrimaryEquationTranslations

@[expose] public section

/-! # Solve the equation modulo all translations of the normal kernel -/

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

theorem displacements (l : ∀ i, List (s i).G)
    (hl : PermList Γ (fun i => (l i).map (s i).old)) :
    Word Γ (fun i => matrix (d i).b ((l i).map (d i).f)) := by
  let m := fun i => (l i).length
  have inc : Inclusion Γ (Γ.bindFin m) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  exact list_map (f := fun i => (d i).f)
    (Atom.Probe.count (l := l) (f := fun i => (s i).old) hl)
      (h.change inc (fun z => (l z.1).get z.2)
        (Atom.Probe.entries (l := l) (f := fun i => (s i).old) hl h.source.m))

theorem image (k : Endpoints Γ w) (a : ∀ i, (d i).silent) :
    Answer Γ s (fun i => ((d i).modTranslations (a i)).up.fibre) := by
  have v : Split Γ (fun i => (d i).modTranslations (a i)) :=
    ⟨h,h.displacements _ h.source.kernel⟩
  exact v.up.stop k (fun i => ((d i).modTranslations (a i)).silent (a i))
    (fun i => (d i).still_up (a i))

end Read
end Equation
end Primary
end Assembly

end Summand

end Node

end GI.LogSquared.FrameRAM
end
