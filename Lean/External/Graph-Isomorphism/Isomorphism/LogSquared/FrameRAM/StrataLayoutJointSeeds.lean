module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutJoint
public import Isomorphism.LogSquared.FrameRAM.SummandAssemblySeeds

@[expose] public section

/-! # Generators and both projections on the joined domain -/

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
namespace Junction

variable (b : Junction)
abbrev mate (x : b.S) := b.q.choose (b.π x)
abbrev raw := bridgeRows b.seeds b.mate b.q.axes

theorem generate : listGroup b.raw = b.joint :=
  bridgeRows_eq _ _ _ _ _ b.top (fun x => (b.q.section_eq (b.π x)).symm) b.q.axes_eq

abbrev pairs := fullList b.joint b.raw b.generate
theorem topPairs : listGroup b.pairs = ⊤ := fullList_eq _ _ _

abbrev left (x : b.S) := b.together (x,b.mate x)
abbrev right (x : b.q.G) := b.together (1,x)

theorem pairMap :
    b.pairs.map b.act = b.seeds.map b.left ++ b.q.axes.map b.right := by
  refine (Node.Summand.Assembly.mapLift b.joint b.raw b.generate b.together).trans ?_
  unfold raw bridgeRows productGenerators
  rw [List.map_nil,List.nil_append,List.map_append,List.map_map,List.map_map]
  rfl

abbrev basis := Node.Summand.Assembly.shorten b.act b.injective b.pairs b.topPairs

theorem basisMap : b.basis.entries.map b.act = compressGenerators (b.pairs.map b.act) :=
  Node.Summand.Assembly.compact_map b.act b.injective b.pairs b.topPairs

end Junction
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
