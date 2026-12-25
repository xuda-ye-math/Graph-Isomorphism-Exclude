module

public import Isomorphism.LogSquared.FrameRAM.SummandAssemblyPrimaryRows

@[expose] public section

/-! # Preserve both endpoint conditions after translating the target -/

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
variable {w : Route} {s : Source w} {d : Equation s} (r : Rows d)
variable (u : d.Slice) (c : GeneratorCoset s.G)

theorem low_eq : (r.tail c).low (carry u c) = s.back c ⁻¹' r.low u := by
  ext g
  change d.ρ.subspaces.act (r.X ⊓ u.U) (g : Tail.group c).val =
    rowSpan (ZMod w.p) (r.ys.map (d.ρ.act c.rep⁻¹)) ⊓ u.U ↔
      d.ρ.subspaces.act (r.X ⊓ u.U) (g.val*c.rep) = r.Y ⊓ u.U
  rw [rowSpan_map,RightAction.act_mul,RightAction.act_eq_iff _ _ _ c.rep,inf u r.Y,eq_comm]
  rfl

theorem high_eq : (r.tail c).high (carry u c) = s.back c ⁻¹' r.high u := by
  ext g
  change d.ρ.subspaces.act (r.X ⊔ u.U) (g : Tail.group c).val =
    rowSpan (ZMod w.p) (r.ys.map (d.ρ.act c.rep⁻¹)) ⊔ u.U ↔
      d.ρ.subspaces.act (r.X ⊔ u.U) (g.val*c.rep) = r.Y ⊔ u.U
  rw [rowSpan_map,RightAction.act_mul,RightAction.act_eq_iff _ _ _ c.rep,sup u r.Y,eq_comm]
  rfl

theorem after_high (hc : answers (some c) = r.high u) :
    (r.tail c).low (carry u c) = s.back c ⁻¹' r.edges u := by
  rw [low_eq]
  ext g
  exact ⟨fun h => ⟨h,hc ▸ (mul_mem_rightSet _ _ _).mpr (g : Tail.group c).property⟩,fun h => h.1⟩

def Fixed := ∀ g, g ∈ r.edges u

theorem after_edges (hc : answers (some c) = r.edges u) :
    (r.tail c).Fixed (carry u c) := by
  intro g
  rw [edges,low_eq,high_eq]
  exact (show s.back c g ∈ r.edges u from hc ▸
    (mul_mem_rightSet _ _ _).mpr (g : Tail.group c).property)

theorem same (h : r.Fixed u) : r.X ⊓ u.U = r.Y ⊓ u.U ∧ r.X ⊔ u.U = r.Y ⊔ u.U := by
  have a : d.ρ.subspaces.act (r.X ⊓ u.U) 1 = r.Y ⊓ u.U ∧
      d.ρ.subspaces.act (r.X ⊔ u.U) 1 = r.Y ⊔ u.U := h 1
  rwa [RightAction.act_one,RightAction.act_one] at a

theorem stable (h : r.Fixed u) : d.ρ.onEnd.Stable (window (r.X ⊔ u.U) (r.X ⊓ u.U)) :=
  d.ρ.window_stable (fun g => (Eq.trans (h g).2 (r.same u h).2.symm))
    (fun g => (Eq.trans (h g).1 (r.same u h).1.symm))
end Rows
end Primary
end Assembly

end Summand

end Node

end GI.LogSquared.FrameRAM
end
