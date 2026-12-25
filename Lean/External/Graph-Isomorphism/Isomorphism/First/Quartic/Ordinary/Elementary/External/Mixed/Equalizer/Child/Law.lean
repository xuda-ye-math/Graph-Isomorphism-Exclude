module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Equalizer.Child.Order

@[expose] public section

/-!
# The retained action inside its parent

The inclusion extends the shrunk wreath element by the identity.
This fixes the omitted slots and preserves exactly the retained
action. The point action is a restriction along the same inclusion.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.EqualizerRAM

open Formula Image GI.Faithful GI.Position GI.Position.Batches GI.Position.Equalizer
open GI.RAM.QuarticProjection.Listed

open GI.RAM.ShortRead GI.RAM.QuarticProjection GI.FiniteAlgebra.Transport

open GI.Position.Batches.Mixed (Presentation Node)

universe v s t

section

variable {G X P L : Type} {ι : Type v} [Group G] [Fintype X] [DecidableEq X]
    [DecidableEq ι] [Group L] {A : GI.Position.Batches.Mixed.Layout G X ι}
    {η : L →* A.ambient} {k b : ℕ}
    (R : Presentation A η P k) (v : P ≃ Fin b)

open GI.Position.Batches.Mixed (inflate_in inflate_out)
open WreathAction

variable [Fintype P] [DecidableEq P] [DecidableEq G] [Finite L]
    (p : Tables.Roster ((subsets A.action).comap η)) (j : p.Index)

namespace Child

variable (g : (A.shrink (p.atRow j)).ambient)

theorem commutes (l : Fin (Fintype.card (A.kept (p.atRow j)))) :
    Ordered.outer A.action R.positionsDomain (A.included (p.atRow j) g)
        (embed R p j l) =
      embed R p j (Ordered.outer (A.shrink (p.atRow j)).action
        (R.child p j).positionsDomain g l) := by
  apply (Ordered.slot R.positionsDomain).injective
  rw [Ordered.outer_apply,slot_embed,slot_embed,Ordered.outer_apply]
  exact (inflate_in g.val _).1

theorem fixed (x : Fin (Fintype.card X)) (hx : ∀ l, embed R p j l ≠ x) :
    Ordered.outer A.action R.positionsDomain (A.included (p.atRow j) g) x = x := by
  apply (Ordered.slot R.positionsDomain).injective
  rw [Ordered.outer_apply]
  apply (inflate_out g.val (x := Ordered.slot R.positionsDomain x) ?_).1
  intro hk
  let y : A.kept (p.atRow j) := ⟨_,hk⟩
  apply hx (Ordered.number (R.child p j).positionsDomain y)
  apply (Ordered.slot R.positionsDomain).injective
  rw [slot_embed]
  exact congrArg Subtype.val ((Ordered.number (R.child p j).positionsDomain).symm_apply_apply y)

theorem suffix :
    back (R.child p j).domain v g = back R.domain v (A.included (p.atRow j) g) :=
  DFunLike.congr_fun
    (back_restrict R.domain v (A.included (p.atRow j)) (A.included_inj (p.atRow j))) g

theorem ambient_eq :
    ambient (R.child p j) v g =
      Lift.block (Fintype.card (A.kept (p.atRow j))) b
        (Ordered.outer (A.shrink (p.atRow j)).action (R.child p j).positionsDomain g,
          back R.domain v (A.included (p.atRow j) g)) := by
  rw [← suffix]
  rfl

end Child

end

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.EqualizerRAM

