module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Equalizer.Compute

@[expose] public section

/-!
# A two-block representation of a position test

The first block records the ordered outer permutation. The second
is the given faithful action, in any prescribed numbering. Evaluating
the inverse of that second permutation reads a right-action image.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.EqualizerRAM

open Formula Image GI.Faithful GI.Position GI.Position.Batches GI.Position.Equalizer
open GI.RAM.QuarticProjection.Listed

open GI.RAM.ShortRead GI.RAM.QuarticProjection GI.FiniteAlgebra.Transport

section

variable {G S X P : Type} [Group G] [Group S] [Fintype X] [DecidableEq X]
    {w : S →* Wreath G X} (d : Tables.Subset.Domain X) (R : Domain w P)
    {b : ℕ} (v : P ≃ Fin b)

def back : S →* Perm b := v.permCongrHom.toMonoidHom.comp R.action.toPerm

def cover : S →* Perm (Fintype.card X + b) :=
  (Lift.block (Fintype.card X) b).comp ((Ordered.outer w d).prod (back R v))

theorem left (g : S) (i : Fin (Fintype.card X)) :
    cover d R v g (Fin.castAdd b i) = Fin.castAdd b (Ordered.outer w d g i) :=
  Lift.left _ _

theorem right (g : S) (i : Fin b) :
    cover d R v g (Fin.natAdd (Fintype.card X) i) =
      Fin.natAdd (Fintype.card X) (back R v g i) :=
  Lift.right _ _

theorem faithful : Function.Injective (cover d R v) := by
  intro g h he
  apply R.injective
  apply v.permCongrHom.injective
  change back R v g = back R v h
  apply Equiv.ext
  intro i
  apply Fin.natAdd_injective b (Fintype.card X)
  rw [← right d,← right d,he]

abbrev mark (i : Fin (Fintype.card X)) := v (R.anchor (Ordered.slot d i))

theorem inverse (g : S) (x : P) :
    (cover d R v g)⁻¹ (Fin.natAdd (Fintype.card X) (v x)) =
      Fin.natAdd (Fintype.card X) (v (R.action.act x g)) := by
  rw [← map_inv,right]
  change Fin.natAdd _ (v (R.action.toPerm g⁻¹ (v.symm (v x)))) = _
  rw [map_inv,v.symm_apply_apply,RightAction.inv_toPerm_apply]

variable [Fintype P] [DecidableEq P] [DecidableEq S]

abbrev paired : Model := numbered d R (cover d R v) (faithful d R v)

theorem front : Spread.Outer (paired d R v) :=
  ⟨Nat.le_add_right _ _,fun g i => congrArg Fin.val (left d R v g i)⟩

end

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.EqualizerRAM

