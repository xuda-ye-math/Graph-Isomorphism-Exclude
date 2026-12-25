module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutOrdinaryMotionRead
public import Isomorphism.LogSquared.FrameRAM.StrataLayoutOrdinaryPacket

@[expose] public section

/-! # All scalar packet inputs are read from the two uncompressed lists -/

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

variable {α : Type} {Γ : Formula.Context α} {s : α → Session}
    {d : ∀ i, Ordinary (s i)}
variable (r : Read Γ d) (h : ∀ i, (d i).Live) (a : ∀ i, (d i).Scalar)
include r

theorem Read.seedRange :
    PermList Γ (fun i => (s i).lifted.entries.map (s i).action) := by
  apply Word.congr r.src.seeds
  intro i
  exact congrArg (Codec.permutation (s i).a.degree).list.put (s i).word.symm

theorem Read.readable : ColumnFrame.Read Γ (fun i => (d i).column (h i) (a i)) := by
  refine ⟨r.left.scalars.field,r.left.chart.size,r.left.rank,r.seedRange,
    r.left.frame r.left.rank (fun i => (d i).x.inside.dimension),
    r.right.frame r.left.rank (fun i => (d i).target (h i)),?_⟩
  intro β Δ e inc g hg γ Ω u sub j l hj hl
  dsimp only [column,packet,ColumnFrame.act] at g hg ⊢
  have t : Read Ω (s := fun i => s (e (u i))) (fun i => d (e (u i))) :=
    r.pull (e := fun i => e (u i)) (Loaded.extend inc sub)
  let gg : ∀ i, (s (e i)).incl.range := g
  have z : Scan.Table Δ (fun i => (s (e i)).action (gg i)) := hg
  have zz := Word.weaken z sub
  exact t.entries (fun i => gg (u i)) zz j l hj hl

end Ordinary
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
