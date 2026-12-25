module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutEquationUp

@[expose] public section

/-! # Compute a restriction containing both the displacements and the target -/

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
variable {s : Session} {d : Equation s}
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
variable {α : Type} {Γ : Formula.Context α}
variable {s : α → Session} {d : ∀ i, Equation (s i)}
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
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
