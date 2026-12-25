module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutOrdinaryContract
public import Isomorphism.LogSquared.FrameRAM.StrataLayoutGroupTrivial
public import Isomorphism.LogSquared.FrameRAM.PlaneBasis

@[expose] public section

/-! # A comparison is free for different ranks or vanishing source and target -/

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
namespace Ordinary

variable {s : Session} (t : Ordinary s)
abbrev other := t.y.inside.dim
def Live := 0 < t.rank ∧ t.rank = t.other

theorem different (ne : t.rank ≠ t.other) : t.hit = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro g hg
  apply ne
  change finrank t.d.F t.x.U = finrank t.d.F t.y.U
  change t.x.U.map (t.ρ.act g).toLinearMap = t.y.U at hg
  rw [← hg,LinearEquiv.finrank_map_eq]

theorem zero (hx : t.rank = 0) (hy : t.other = 0) : t.hit = Set.univ := by
  have x : t.x.U = ⊥ := Submodule.finrank_eq_zero.mp hx
  have y : t.y.U = ⊥ := Submodule.finrank_eq_zero.mp hy
  apply Set.eq_univ_of_forall
  intro g
  change t.x.U.map (t.ρ.act g).toLinearMap = t.y.U
  rw [x,y,Submodule.map_bot]

section

variable {α : Type} {Γ : Formula.Context α} {s : α → Session}
    {d : ∀ i, Ordinary (s i)}

theorem Read.same (h : Read Γ d) :
    Num Γ (fun i => bit ((d i).rank = (d i).other)) := by
  apply (Num.iteEq h.left.rank h.right.rank (Num.const Γ 1) (Num.const Γ 0)).congr
  intro i
  split
  · exact (bit_true ‹_›).symm
  · exact (bit_false ‹_›).symm

end
end Ordinary
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
