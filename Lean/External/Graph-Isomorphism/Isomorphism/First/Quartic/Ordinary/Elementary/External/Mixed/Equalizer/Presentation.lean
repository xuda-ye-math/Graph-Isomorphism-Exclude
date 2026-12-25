module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Equalizer.Run
public import GIReduce.Position.Batches.Mixed.Dispatch

@[expose] public section

/-!
# Shared numbering for ambient and actual groups

Both groups use exactly the same positions and anchor list.
The actual group is read through the given injection. Restriction
preserves the list of generators and both numbered blocks.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.EqualizerRAM

open Formula Image GI.Faithful GI.Position GI.Position.Batches GI.Position.Equalizer
open GI.RAM.QuarticProjection.Listed

open GI.RAM.ShortRead GI.RAM.QuarticProjection GI.FiniteAlgebra.Transport

section

variable {G S X P L : Type} [Group G] [Group S] [Fintype X] [DecidableEq X] [Group L]
    {w : S →* Wreath G X} (d : Tables.Subset.Domain X) (R : Domain w P)
    {b : ℕ} (v : P ≃ Fin b) (η : L →* S) (hi : Function.Injective η)

omit [Fintype X] [DecidableEq X] in
theorem back_restrict : back (R.restrict η hi) v = (back R v).comp η := by
  apply MonoidHom.ext
  intro g
  apply Equiv.ext
  intro y
  change v ((R.action.comap η).toPerm g (v.symm y)) = v (R.action.toPerm (η g) (v.symm y))
  rw [RightAction.toPerm_apply,RightAction.toPerm_apply,RightAction.comap_act,map_inv]

theorem cover_restrict : cover d (R.restrict η hi) v = (cover d R v).comp η := by
  unfold cover
  rw [back_restrict]
  rfl

end

open GI.Position.Batches.Mixed (Presentation Node)

universe v s t

section

variable {G X P L : Type} {ι : Type v} [Group G] [Fintype X] [DecidableEq X]
    [DecidableEq ι] [Group L] {A : GI.Position.Batches.Mixed.Layout G X ι}
    {η : L →* A.ambient} {k b : ℕ}
    (R : Presentation A η P k) (v : P ≃ Fin b)

abbrev ambient := cover R.positionsDomain R.domain v
abbrev actual := (ambient R v).comp η
abbrev anchors := Codec.nat.list.put (ranks R.positionsDomain R.domain v)

theorem actual_eq :
    cover R.positionsDomain (R.domain.restrict η R.injective) v = actual R v :=
  cover_restrict _ _ _ _ _

theorem ambient_faithful : Function.Injective (ambient R v) :=
  faithful _ _ _

theorem actual_faithful : Function.Injective (actual R v) :=
  (ambient_faithful R v).comp R.injective

end

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.EqualizerRAM

