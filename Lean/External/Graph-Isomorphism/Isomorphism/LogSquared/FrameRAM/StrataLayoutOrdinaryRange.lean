module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutGroupBill
public import Isomorphism.LogSquared.FrameRAM.StrataLayoutFrameCharge

@[expose] public section

/-! # Represent the current subgroup on its faithful range -/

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

namespace Session
variable (s : Session)

abbrev copy := MulEquiv.ofBijective s.incl.rangeRestrict
  ⟨fun _ _ h => s.injective (congrArg Subtype.val h),s.incl.rangeRestrict_surjective⟩
abbrev back := s.copy.symm.toMonoidHom
abbrev action := s.a.act.comp s.incl.range.subtype

theorem restore (g : s.incl.range) : s.incl (s.back g) = g.val :=
  congrArg Subtype.val (s.copy.apply_symm_apply g)

theorem table (g : s.incl.range) : s.old (s.back g) = s.action g :=
  congrArg s.a.act (s.restore g)

def lifted : Seeds s.incl.range where
  entries := s.seeds.entries.map s.incl.rangeRestrict
  top := by rw [listGroup_map,s.seeds.top,Subgroup.map_top_of_surjective _ s.incl.rangeRestrict_surjective]
  short := by rw [List.length_map, ← Nat.card_congr s.copy.toEquiv]; exact s.seeds.short

theorem word : s.lifted.entries.map s.action = s.seeds.entries.map s.old := by
  rw [lifted,List.map_map]
  rfl

end Session

end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
