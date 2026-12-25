module

public import Isomorphism.LogSquared.FrameRAM.SummandAssemblyPrimaryMatrixLift

@[expose] public section

/-! # The two necessary comparisons at a stable primary layer -/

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
structure Rows {w : Route} {s : Source w} (d : Equation s) where
  xs : List d.V
  ys : List d.V

namespace Rows
variable {w : Route} {s : Source w} {d : Equation s} (r : Rows d)
abbrev X := rowSpan (ZMod w.p) r.xs
abbrev Y := rowSpan (ZMod w.p) r.ys
def hit := {g | d.ρ.subspaces.act r.X g = r.Y}

variable (u : d.Slice)

def high := {g | d.ρ.subspaces.act (r.X ⊔ u.U) g = r.Y ⊔ u.U}
def low := {g | d.ρ.subspaces.act (r.X ⊓ u.U) g = r.Y ⊓ u.U}
def edges := r.low u ∩ r.high u

theorem inf (A : Submodule (ZMod w.p) d.V) (g : s.G) :
    d.ρ.subspaces.act (A ⊓ u.U) g = d.ρ.subspaces.act A g ⊓ u.U := by
  rw [LinearRight.subspaces_act,Submodule.map_inf _ (d.ρ.bijective g).1,
    ← d.ρ.subspaces_act u.U,u.stable]
  rfl

theorem sup (A : Submodule (ZMod w.p) d.V) (g : s.G) :
    d.ρ.subspaces.act (A ⊔ u.U) g = d.ρ.subspaces.act A g ⊔ u.U := by
  rw [LinearRight.subspaces_act,Submodule.map_sup,← d.ρ.subspaces_act u.U,u.stable]
  rfl

theorem project : r.hit ⊆ r.edges u := by
  intro g hg
  change d.ρ.subspaces.act r.X g = r.Y at hg
  exact ⟨(inf u _ _).trans (by rw [hg]),(sup u _ _).trans (by rw [hg])⟩

def up : Rows u.up := ⟨r.xs.map u.U.mkQ,r.ys.map u.U.mkQ⟩

theorem up_eq : (r.up u).hit = r.high u := by
  ext g
  change (rowSpan (ZMod w.p) (r.xs.map u.U.mkQ)).map
    ((d.ρ.quotient u.U u.stable).act g) = rowSpan (ZMod w.p) (r.ys.map u.U.mkQ) ↔
      d.ρ.subspaces.act (r.X ⊔ u.U) g = r.Y ⊔ u.U
  rw [row_span_map,row_span_map,← Submodule.map_comp,
    show ((d.ρ.quotient u.U u.stable).act g).comp u.U.mkQ =
      u.U.mkQ.comp (d.ρ.act g) from rfl,Submodule.map_comp,
    ← (Submodule.comap_injective_of_surjective u.U.mkQ_surjective).eq_iff,
    Submodule.comap_map_eq,Submodule.comap_map_eq,Submodule.ker_mkQ,sup]
  rfl

variable (c : GeneratorCoset s.G)
def tail : Rows (d.tail c) := ⟨r.xs,r.ys.map (d.ρ.act c.rep⁻¹)⟩

theorem tail_eq : (r.tail c).hit = s.back c ⁻¹' r.hit := by
  ext g
  change d.ρ.subspaces.act r.X (g : Tail.group c).val =
    rowSpan (ZMod w.p) (r.ys.map (d.ρ.act c.rep⁻¹)) ↔
      d.ρ.subspaces.act r.X (g.val*c.rep) = r.Y
  rw [rowSpan_map,RightAction.act_mul,RightAction.act_eq_iff _ _ _ c.rep,eq_comm]
  rfl

def carry : (d.tail c).Slice where
  U := u.U
  stable g := u.stable (g : Tail.group c).val
  rows := u.rows
  spans := u.spans

end Rows
end Primary
end Assembly

end Summand

end Node

end GI.LogSquared.FrameRAM
end
