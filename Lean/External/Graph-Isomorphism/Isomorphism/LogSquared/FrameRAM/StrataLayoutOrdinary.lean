module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutGroupRead

@[expose] public section

/-! # A projective comparison over an explicitly displayed extension -/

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
structure Ordinary (s : Session) where
  d : Plane s.p
  ρ : ProjectiveRight d.F s.G d.V
  x : d.Flat
  y : d.Flat

namespace Ordinary
variable {s : Session} (t : Ordinary s)
abbrev rank := t.x.inside.dim
abbrev hit := {g | t.ρ.subspaces.act t.x.U g = t.y.U}
abbrev work := t.rank * t.d.n
abbrev price := 2 * s.M^3 * t.work

theorem rank_eq : t.rank = finrank t.d.F t.x.U := rfl
theorem charge : t.work = t.d.e * (t.rank * t.d.dim) := by
  rw [work,← t.d.total,Nat.mul_left_comm]

variable {α : Type}
structure Read (Γ : Formula.Context α) {s : α → Session} (d : ∀ i, Ordinary (s i)) : Prop where
  src : Session.Read Γ s
  left : Plane.Display Γ (d := fun i => (d i).d) (fun i => (d i).x)
  right : Plane.Display Γ (d := fun i => (d i).d) (fun i => (d i).y)
  move : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ (g : ∀ i, (s (e i)).G) (x : ∀ i, (d (e i)).d.V),
      Scan.Table Δ (fun i => (s (e i)).old (g i)) →
      Word Δ (fun i => (d (e i)).d.put (x i)) →
      Word Δ (fun i => (d (e i)).d.put ((d (e i)).ρ.act (g i) (x i)))

end Ordinary
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
