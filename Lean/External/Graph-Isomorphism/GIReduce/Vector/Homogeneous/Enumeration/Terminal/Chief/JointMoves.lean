module

public import GIReduce.Vector.Homogeneous.Enumeration.Terminal.Chief.Frames
public import GIReduce.Vector.Homogeneous.Enumeration.Terminal.Chief.Routed

@[expose] public section

/-!
# Comparing the lifted route on every native factor

The route acts independently on the original, unprojected factors.
All three comparisons are uniform in the entire tuple of vectors.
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

set_option maxHeartbeats 1700000

section
variable (z)

abbrev chartVector (i : C.activeSlots ⊕ C.otherSlots) :=
  FourthPower.Space N.powerBase.K (Fin (C.refinement.dim i) → N.powerBase.K)

abbrev slotPieces (i : C.activeSlots ⊕ C.otherSlots) :
    Pieces N.powerBase.K (chartVector (C := C) i) := z.scheme.pieces i

def rowSpace (i : C.activeSlots ⊕ C.otherSlots) :=
  (z.slotPieces i).W (z.label i)

@[instance_reducible] def rowAdd (i : C.activeSlots ⊕ C.otherSlots) : AddCommGroup (z.rowSpace i) :=
  (z.slotPieces i).add (z.label i)

attribute [local instance] rowAdd

@[instance_reducible] def rowMod (i : C.activeSlots ⊕ C.otherSlots) : Module N.powerBase.K (z.rowSpace i) :=
  (z.slotPieces i).module (z.label i)

attribute [local instance] rowMod

abbrev projectSlot (i : C.activeSlots ⊕ C.otherSlots) :
    chartVector (C := C) i →ₗ[N.powerBase.K] z.rowSpace i :=
  (z.slotPieces i).q (z.label i)

abbrev mixedMotion := @SlotSplit.routedMotion C.activeSlots C.otherSlots z.group N.powerBase.K
    (∀ j, z.localTypes j) _ _ _ _ _ z.perm z.rowSpace z.rowAdd z.rowMod
  z.motion (fun _ _ => rfl) z.split z.orbit z.lettersAt _ _ z.labels z.J z.hJ z.groups z.copies z.bigAction

abbrev projectAll (v : ∀ i, chartVector (C := C) i) :=
  fun i => z.projectSlot i (v i)

end

attribute [local instance] rowAdd rowMod

namespace Routing

def Aligned (i : C.activeSlots ⊕ C.otherSlots) : Prop :=
  ∃ c : N.powerBase.Kˣ, ∀ v, z.projectSlot i
    ((C.refined N.powerBase.K).motion.fourth.move ((h.route.extend C.otherSlots).letter i) v i) =
      (c : N.powerBase.K) • z.mixedMotion.move w (z.projectAll v) i

theorem aligned_small (a : z.Small) : h.Aligned (.inl a.val) := by
  obtain ⟨c,hc⟩ := h.frames a
  refine ⟨c,fun v => ?_⟩
  apply (z.localFrame _ a rfl).injective
  refine Eq.trans ?_ (map_smul (z.localFrame _ a rfl) (c : N.powerBase.K)
    (z.mixedMotion.move w (z.projectAll v) (.inl a.val))).symm
  exact (hc (fun i => v (.inl i))).trans (congrArg (fun y => (c : N.powerBase.K) • y)
    (@SlotSplit.routed_small C.activeSlots C.otherSlots z.group N.powerBase.K
        (∀ j, z.localTypes j) _ _ _ _ _ z.perm z.rowSpace z.rowAdd z.rowMod
        z.motion (fun _ _ => rfl) z.split z.orbit z.lettersAt _ _ z.labels z.J z.hJ
      z.groups z.copies z.bigAction w (z.projectAll v) a).symm)

theorem aligned_big (b : z.Big) : h.Aligned (.inl b.val) := by
  obtain ⟨c,hc⟩ := z.token_word b.val (z.compressed b) (h.big_ok b)
  refine ⟨c,fun v => ?_⟩
  let u := fun i => v (.inl i)
  change z.projectAt b.val (C.movingSystem.fourth.move (h.route.letter b.val) u b.val) = _
  rw [h.big_letter]
  exact (congrArg (z.projectAt b.val)
    (C.movingSystem.atSlot_fourth b.val (h.big b) u).symm).trans <|
    (hc _).trans <| congrArg (fun y => (c : N.powerBase.K) • y)
      (@SlotSplit.routed_big C.activeSlots C.otherSlots z.group N.powerBase.K
        (∀ j, z.localTypes j) _ _ _ _ _ z.perm z.rowSpace z.rowAdd z.rowMod
        z.motion (fun _ _ => rfl) z.split z.orbit z.lettersAt _ _ z.labels z.J z.hJ
        z.groups z.copies z.bigAction w (z.projectAll v) b).symm

theorem aligned_line (j : C.otherSlots) : h.Aligned (.inr j) := by
  refine ⟨1,fun v => ?_⟩
  rw [Units.val_one,one_smul]
  exact (congrArg (z.projectSlot (.inr j))
    ((C.refined N.powerBase.K).motion.fourth.one (.inr j) v)).trans
      (@SlotSplit.routed_line C.activeSlots C.otherSlots z.group N.powerBase.K
        (∀ j, z.localTypes j) _ _ _ _ _ z.perm z.rowSpace z.rowAdd z.rowMod
        z.motion (fun _ _ => rfl) z.split z.orbit z.lettersAt _ _ z.labels z.J z.hJ
        z.groups z.copies z.bigAction w (z.projectAll v) j).symm

theorem aligned : ∀ i, h.Aligned i := by
  rintro (i|j)
  · by_cases hi : z.split.large i
    · exact h.aligned_big ⟨i,hi⟩
    exact h.aligned_small ⟨i,hi⟩
  exact h.aligned_line j

end Routing
end AtomRow
end GI.Vector.Affine.Frame.Chief

end
