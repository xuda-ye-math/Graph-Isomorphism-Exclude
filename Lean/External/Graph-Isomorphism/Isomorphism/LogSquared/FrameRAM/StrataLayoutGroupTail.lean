module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutGroupBill
public import Isomorphism.LogSquared.FrameRAM.StrataLayoutGroupRead
public import Isomorphism.LogSquared.FrameRAM.SummandAssemblyPrimaryNarrow

@[expose] public section

/-! # Restrict a session to the stabilizer behind a successful comparison -/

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
open Blocks.Sections
namespace Session
variable (s : Session) (c : GeneratorCoset s.G)

def tail := s.restrict (Tail.group c) (Bands.Data.tailSeeds c)
abbrev onto (g : (s.tail c).G) := (g : Tail.group c).val*c.rep

theorem cover {A : Set s.G} (h : A ⊆ answers (some c)) :
    s.onto c '' (s.onto c ⁻¹' A) = A := by
  apply Set.image_preimage_eq_of_subset
  intro g hg
  exact ⟨(⟨g*c.rep⁻¹,h hg⟩ : Tail.group c),inv_mul_cancel_right _ _⟩

variable {α : Type} {Γ : Formula.Context α} {s : α → Session}
    {A D : ∀ i, Set (s i).G} {m n : α → ℕ}

theorem Read.tail (h : Read Γ s) (c : ∀ i, GeneratorCoset (s i).G)
    (hc : PermList Γ (fun i => (c i).generators.map (s i).old)) :
    Read Γ (fun i => (s i).tail (c i)) :=
  h.restrict (fun i => Tail.group (c i)) (fun i => Bands.Data.tailSeeds (c i))
    (Transversal.generators (fun i => (s i).old) (fun i => (s i).faithful)
      c h.degree hc (fun _ => groupMember) (fun _ => groupMember_spec))
end Session
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
