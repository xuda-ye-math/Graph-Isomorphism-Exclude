module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutOrdinaryInterval
public import Isomorphism.LogSquared.FrameRAM.MovesFactor
public import GITheory.LogSquared.Classical.Split

@[expose] public section

/-! # Irreducibility before taking a transporter subgroup -/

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
variable {s : Session} (t : Ordinary s) (j : ℕ)

abbrev Simple {v : Session} (a : Ordinary v) :=
  GI.LogSquared.Classical.Natural.InnerIrreducible a.ρ (MonoidHom.id v.G)

theorem simple : (t.factor j).Simple := by
  intro Y hy
  refine Moves.simpleFactor (F := t.d.F) (W := ((t.component (j+1)).U.map (t.component j).U.mkQ)) (L := (t.component j).U) (R := (t.component (j+1)).U)
    (fun g v => t.ρ.act g v) (fun g v => (t.factor j).ρ.act g v)
    (t.upward j) (t.face j).U.subtype (t.face j).U.subtype_injective
    (Submodule.range_subtype (t.face j).U) ?_ ?_ Y hy
  · intro g v x e
    exact (congrArg ((t.stage j).ρ.act g) e).trans (t.cover.down_mk (t.retained j) g x)
  intro X hx
  refine t.gap_simple j X (t.cover.stable_of_le ?_)
  rintro g _ ⟨v,hv,rfl⟩
  exact hx g v hv

end Ordinary
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
