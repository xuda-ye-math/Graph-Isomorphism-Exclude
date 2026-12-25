module

public import Isomorphism.LogSquared.FrameRAM.SummandSlotFilter
public import Isomorphism.LogSquared.CoordinateRAM.PointScanLaw

@[expose] public section

/-! # Multiplication tests on the two sides of a surviving pair -/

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
open GI.LogSquared.Wide.Wire GI.RAM.ShortRead
namespace Slot
open CoordinatePlay.PointBoard
theorem atNumber {G : Type} [Group G] (t : CoverTable G) (x : G) :
    t.rows[Roster.rank t x]?.getD 1 = x := by
  rw [List.getElem?_eq_getElem (show Roster.rank t x < t.rows.length from (Roster.position t x).isLt)]
  exact Roster.retrieve t x

theorem rankedLaw {G : Type} [Group G] (t : CoverTable G) (x y z : G) :
    law t.rows (Roster.rank t x) (Roster.rank t y) (Roster.rank t z) = (x * y = z) := by
  rw [law,atNumber,atNumber,atNumber]

theorem chart (u : Slot) : MatchPlay.scanLaw u.deck = law u.right.rows := by
  rw [MatchPlay.scanLaw,u.hit]
  exact (MatchPlay.coverLaw u.deck u.pick u.correct).symm

namespace Read
variable {u : α → Slot} (h : Read Γ u)
include h

theorem rightTest (x y z : ∀ i, (u i).model.cover.G)
    (hx : Num Γ (fun i => Roster.rank (u i).right (x i)))
    (hy : Num Γ (fun i => Roster.rank (u i).right (y i)))
    (hz : Num Γ (fun i => Roster.rank (u i).right (z i))) :
    Num Γ (fun i => bit (x i * y i = z i)) := by
  apply (MatchPlay.lawOfScan h.ready hx hy hz).congr
  intro i
  rw [chart,rankedLaw]

theorem leftTest (x y z : ∀ i, (u i).D.H)
    (hx : Num Γ (fun i => Roster.rank (u i).left (x i)))
    (hy : Num Γ (fun i => Roster.rank (u i).left (y i)))
    (hz : Num Γ (fun i => Roster.rank (u i).left (z i))) :
    Num Γ (fun i => bit (x i * y i = z i)) := by
  have m := h.full.mul x y (hx.congr fun i => (u i).left_rank _)
    (hy.congr fun i => (u i).left_rank _)
  apply (bit_eq_num m (hz.congr fun i => (u i).left_rank _)).congr
  intro i
  exact congrArg bit (propext (Fin.val_inj.trans (u i).image.display.rank.injective.eq_iff))

end Read
end Slot

end Summand

end Node

end GI.LogSquared.FrameRAM
end
