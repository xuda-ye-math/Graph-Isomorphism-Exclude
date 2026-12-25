module

public import Isomorphism.LogSquared.FrameRAM.SummandSlot
public import Isomorphism.LogSquared.CoordinateRAM.PointScanRows

@[expose] public section

/-! # Read both projections into the same faithful simple group -/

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
variable (u : Slot)
abbrev left := u.D.elements
abbrev right := u.model.cover.elements

theorem left_rank (x : u.D.H) : Roster.rank u.left x = (u.image.display.rank x).val := by
  rw [← Roster.rank_at u.left (u.image.display.rank x)]
  exact congrArg (Roster.rank u.left) (u.image.display.rank.symm_apply_apply x).symm

theorem result : MatchPlay.resultRows u.deck = u.right.rows.map u.model.cover.project := by
  rw [MatchPlay.resultRows,u.hit]
  exact MatchPlay.trialList_eq u.deck u.pick u.correct

theorem left_image (x : u.D.H) :
    u.plan.projection u.j.val (u.s.into (u.image.lift x).val) = u.D.q x := by
  exact congrArg u.D.q (u.image.section_eq x)

theorem projected {A B : Type} (t : CoverTable A) (f : A → B) (y : A) :
    (t.rows.map f).get ((Roster.position t y).cast (List.length_map f).symm) = f y := by
  rw [List.get_eq_getElem,List.getElem_map]
  exact congrArg f (Roster.retrieve _ _)

namespace Read
variable {u : α → Slot} (h : Read Γ u)
include h

theorem source (x : ∀ i, (u i).D.H) (hx : Num Γ (fun i => Roster.rank (u i).left (x i))) :
    MatchPlay.Mark Γ (fun i => (u i).deck) (fun i => (u i).D.q (x i)) := by
  let b := fun i => (u i).s.into (((u i).image.lift (x i)).val)
  have t : Scan.Table Γ (fun i => (u i).plan.v.act (b i)) := by
    apply Word.congr (h.full.entry (fun i => (u i).image.display.rank (x i))
      (hx.congr fun i => (u i).left_rank _))
    intro i
    exact congrArg (fun f : (u i).s.base →* Perm (u i).s.v.degree =>
      (Codec.permutation _).put (f (b i))) (u i).s.restricted_action.symm
  apply h.simple.mark
  apply (h.simple.locate (x := b) t).congr
  intro i
  dsimp only [b]
  rw [left_image]

theorem images : MatchPlay.Items Γ (fun i => (u i).deck)
    (fun i => (u i).right.rows.map (u i).model.cover.project) := by
  apply Word.congr (MatchPlay.scanRows h.ready)
  intro i
  exact congrArg (u i).deck.block (u i).result

theorem count : Num Γ (fun i => (u i).right.rows.length) :=
  h.images.count.congr fun _ => List.length_map _

theorem target (y : ∀ i, (u i).model.cover.G) (hy : Num Γ (fun i => Roster.rank (u i).right (y i))) :
    MatchPlay.Mark Γ (fun i => (u i).deck) (fun i => (u i).model.cover.project (y i)) := by
  apply Word.congr (h.images.get h.ready (fun i => (Roster.position (u i).right (y i)).cast
    (List.length_map _).symm) hy)
  intro i
  exact congrArg (u i).deck.mark (projected (u i).right (u i).model.cover.project (y i))

end Read
end Slot

end Summand

end Node

end GI.LogSquared.FrameRAM
end
