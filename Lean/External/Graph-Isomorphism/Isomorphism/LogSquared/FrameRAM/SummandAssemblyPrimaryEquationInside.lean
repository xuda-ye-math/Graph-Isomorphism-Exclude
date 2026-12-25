module

public import Isomorphism.LogSquared.FrameRAM.SummandAssemblyPrimaryEquationSilent
public import GIReduce.Algebra.Finite.Transport.Cut

@[expose] public section

/-! # Restrict a displacement problem to an invariant subspace containing its values -/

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
variable {w : Route} {s : Source w} {d : Equation s}
namespace Slice
variable (u : Slice d)

abbrev innerBasis := explicitBasis d.b u.U u.rows u.spans

structure Contains : Prop where
  values : ∀ g, d.f g ∈ u.U
  target : d.y ∈ u.U

variable (hc : u.Contains)
def inside : Equation s where
  V := u.U
  n := u.innerBasis.1
  b := u.innerBasis.2
  E := {
    linear := d.ρ.subaction u.U u.stable
    delta := fun g => ⟨d.f g,hc.values g⟩
    law := fun g t => Subtype.ext (d.E.law g t)
    target := ⟨d.y,hc.target⟩ }

theorem same : (u.inside hc).fibre = d.fibre := by
  ext g
  exact Subtype.ext_iff

end Slice
end Equation

namespace Equation
variable {w : α → Route} {s : ∀ i, Source (w i)} {d : ∀ i, Equation (s i)}
namespace Split
variable {c : ∀ i, Slice (d i)} (h : Split Γ c)
include h

theorem embed : BasisRAM.Map Γ (V := fun i => (c i).U)
    (fun i => (c i).innerBasis.2) (fun i => (d i).b)
    (fun i => (c i).U.subtype) :=
  h.data.base.embedded (fun i => (c i).U) _ (fun i => (c i).spans) h.rows

theorem inside (hc : ∀ i, (c i).Contains) : Read Γ (fun i => (c i).inside (hc i)) := by
  refine ⟨h.data.source,h.embed.source,?_,?_,?_⟩
  · exact h.embed.back (fun i => (c i).U.subtype_injective)
      (fun i => ⟨(d i).y,(hc i).target⟩) h.data.target
  · intro β Δ e inc g hg
    have z := (h.pull inc).embed
    exact (z.thenMap (h.data.action inc g hg)).factor z
      (fun i => (c (e i)).U.subtype_injective) (fun i => ((c (e i)).inside (hc (e i))).ρ.act (g i))
      (fun _ _ => rfl)
  intro β Δ e inc g hg
  exact (h.pull inc).embed.back (fun i => (c (e i)).U.subtype_injective)
    (fun i => ⟨(d (e i)).f (g i),(hc (e i)).values _⟩) (h.data.change inc g hg)
end Split
end Equation
end Primary
end Assembly

end Summand

end Node

end GI.LogSquared.FrameRAM
end
