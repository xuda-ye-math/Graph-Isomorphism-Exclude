module

public import GIReduce.Vector.Homogeneous.Enumeration.Terminal.Chief.Positions
public import GIReduce.Vector.Homogeneous.Enumeration.Terminal.Chief.Comparison

@[expose] public section

/-!
# Local comparisons in the joint coordinate

Each stationary action agrees projectively with the corresponding
slot action. This includes an arbitrary basis change when the projected
space has positive dimension and also covers the zero quotient.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Chief

open GI.Vector.Coordinates GI.Vector.Source.Atoms GI.FiniteAlgebra Equiv Module
open GI.Faithful.Ordinary.Elementary.Completion.Ticket

attribute [local instance] FourthPower.spaceGroup FourthPower.spaceModule

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} [DecidableEq P] [Nontrivial N.V] {C : N.Chief}

namespace AtomRow

variable (z : C.AtomRow) (i : C.activeSlots)

theorem projection (g : z.group) (v : FourthPower.Space N.powerBase.K
    (C.movingSpace (C.activePerm g.val i))) :
    z.motion.lift g (.inl i) (z.projectAt (C.activePerm g.val i) v) =
      z.projectAt i (fourth N.powerBase.K (C.movingSystem.lift g.val i) v) :=
  z.scheme.fixed_slot z.label (z.family.stabilizer z.family.numbering z.row g) (.inl i) v

theorem comparison (g : SlotOrbit.Fix z.perm i)
    {G : Type} [Group G] (T : Normalized N.powerBase.K G (z.spaceAt i)) (t : G)
    (ht : ∃ c : N.powerBase.Kˣ, ∀ v, z.projectAt i (z.fixedAt i g v) =
      (c : N.powerBase.K) • T.act t (z.projectAt i v)) :
    ∃ c : N.powerBase.Kˣ, ∀ v, z.motion.move g.val v (.inl i) =
      (c : N.powerBase.K) • T.act t (v (.inl i)) := by
  obtain ⟨c,hc⟩ := ht
  refine ⟨c,fun v => ?_⟩
  let w := fun k => ((C.simpleSlots z.main).pieces k).four.lift (z.simpleLabel k) (v (.inl k))
  have hw (k : C.activeSlots) : z.projectAt k (w k) = v (.inl k) :=
    ((C.simpleSlots z.main).pieces k).four.lift_eq (z.simpleLabel k) _
  have he : z.fixedAt i g (w i) =
      fourth N.powerBase.K (C.movingSystem.lift g.val.val i) (w (C.activePerm g.val.val i)) :=
    C.movingSystem.atSlot_fourth i (SlotOrbit.up C.activePerm z.group i g) w
  exact (congrArg (z.motion.lift g.val (.inl i)) (hw (C.activePerm g.val.val i)).symm).trans <|
    (z.projection i g.val _).trans <| (congrArg (z.projectAt i) he.symm).trans <|
      (hc _).trans (congrArg (fun y => (c : N.powerBase.K) • T.act t y) (hw i))

set_option maxHeartbeats 800000 in
theorem fixedLarge :
    SlotSplit.Fixed (Ω := z.lettersAt) (π := z.perm) z.motion z.split (Equiv.refl (C.activeSlots ⊕ C.otherSlots))
      z.labels z.J z.q z.bigAction :=
  fun j g => z.comparison j.val g (z.bigAction j) (toFormal _ _ (z.q j g))
    (z.observed_factor j.val (z.compressed j) g)

theorem fixedSmall (j : z.Small) (g : SlotOrbit.Fix z.split.moving j) :
    ∃ c : N.powerBase.Kˣ, ∀ v, z.motion.move g.val v (.inl j.val) =
      (c : N.powerBase.K) • (z.smallAction j).act ((z.smallGroup j).read g) (v (.inl j.val)) :=
  z.comparison j.val (z.split.atSmall j g) (z.smallAction j) ((z.smallGroup j).read g)
    (z.small_factor j g)

end AtomRow
end GI.Vector.Affine.Frame.Chief

end
