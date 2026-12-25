module

public import GIReduce.Vector.Homogeneous.Enumeration.Terminal.Chief.Path
public import GIReduce.Vector.Homogeneous.Enumeration.Terminal.Chief.Fiber

@[expose] public section

/-!
# Transporting an independent word across the two quotient frames

The word acts before projection. The comparison after projection
uses the same reading stored in the mixed ambient element.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Chief

open GI.Vector.Coordinates GI.Vector.Source.Atoms GI.FiniteAlgebra Equiv Module
open GI.Faithful.Ordinary.Elementary.Completion.Ticket

attribute [local instance] FourthPower.spaceGroup FourthPower.spaceModule

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} [DecidableEq P] [Nontrivial N.V] {C : N.Chief}

attribute [local irreducible] GI.Vector.Affine.Frame.Chief.letterCount

namespace AtomRow

open Independent

variable {z : C.AtomRow} {w : z.table.AmbientAt} (h : z.Routing w)

set_option maxHeartbeats 750000

variable (z) in
abbrev localFrame (j : z.orbit.Rep) (a : z.Small) (ha : z.orbit.kind a = j) :=
  SlotOrbit.frame z.motion z.orbit (fun x => Sum.inl x.val) (fun _ _ => rfl) j a ha

variable (z) in
theorem localFrame_project (j : z.orbit.Rep) (a : z.Small) (ha : z.orbit.kind a = j)
    (v : ∀ i, FourthPower.Space N.powerBase.K (C.movingSpace i)) :
    z.localFrame j a ha (z.projectAt a.val
      (C.movingSystem.fourth.move (z.orbit.transport a).val v a.val)) =
      z.projectAt (z.orbit.embed j).val (v (z.orbit.embed j).val) := by
  have e := SlotOrbit.frame_apply z.motion z.orbit (fun x => Sum.inl x.val)
    (fun _ _ => rfl) j a ha
    (fun i => (z.scheme.pieces i).q (z.label i) (Join.expand (fun j =>
      FourthPower.Space N.powerBase.K (Fin (C.refinement.dim j) → N.powerBase.K)) v i))
  exact (congrArg (z.localFrame j a ha)
    (z.projection a.val (z.orbit.transport a) (v _)).symm).trans e

variable (z) in
theorem small_word_action (j : z.Small) (g : C.slotFix j.val) (a : (z.smallGroup j).L)
    (hg : z.smallToken j g = some a) :
    ∃ c : N.powerBase.Kˣ, ∀ v, z.projectAt j.val (C.movingSystem.fourth.move g.val v j.val) =
      (c : N.powerBase.K) • (z.smallAction j).act a (z.projectAt j.val (v j.val)) := by
  obtain ⟨c,hc⟩ := (z.reader j).word hg
  refine ⟨c,fun v => ?_⟩
  exact (congrArg (z.projectAt j.val) (C.movingSystem.atSlot_fourth j.val g v).symm).trans (hc _)

variable (z) in
abbrev copies := LocalProduct.action z.localTypes
  (fun j => z.smallAction (z.orbit.embed j))

namespace Routing

theorem frames (a : z.Small) :
    ∃ c : N.powerBase.Kˣ, ∀ v,
      z.localFrame (z.orbit.kind a) a rfl
        (z.projectAt a.val (C.movingSystem.fourth.move (h.route.letter a.val) v a.val)) =
      (c : N.powerBase.K) • (z.copies (z.orbit.kind a)).act
        ⟨z.table.decodeShift.step w a,z.table.decodeShift.mem w a⟩
        (z.localFrame (z.orbit.kind a) (z.source w a) (z.table.sources_kind w a)
          (z.projectAt (z.source w a).val (v (z.source w a).val))) :=
  quotient_frame C.movingSystem.fourth z.projectAt
    (z.localFrame (z.orbit.kind a) a rfl)
    (z.localFrame (z.orbit.kind a) (z.source w a) (z.table.sources_kind w a))
    _ (z.orbit.transport a).val (z.orbit.transport (z.source w a)).val
    (h.small a).val (h.route.letter a.val) (h.transport a)
    (z.localFrame_project _ _ _) (z.localFrame_project _ _ _)
    (z.small_word_action (z.representative a) (h.small a) _ (h.small_ok a))

end Routing
end AtomRow
end GI.Vector.Affine.Frame.Chief

end
