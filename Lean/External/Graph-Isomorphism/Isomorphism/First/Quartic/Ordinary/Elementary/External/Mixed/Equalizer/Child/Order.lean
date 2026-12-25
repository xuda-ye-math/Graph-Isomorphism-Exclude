module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Equalizer.Child.Slots

@[expose] public section

/-!
# Position order across a mixed cut

Every child position is a retained parent position. We use this
inclusion in the two supplied orders, without picking any new
enumeration of the retained set.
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

def embed : Fin (Fintype.card (A.kept (p.atRow j))) ↪ Fin (Fintype.card X) where
  toFun l := Ordered.number R.positionsDomain
    (Ordered.slot (R.child p j).positionsDomain l).val
  inj' _ _ h := (Ordered.slot _).injective
    (Subtype.ext ((Ordered.number R.positionsDomain).injective h))

theorem slot_embed (l : Fin (Fintype.card (A.kept (p.atRow j)))) :
    Ordered.slot R.positionsDomain (embed R p j l) =
      (Ordered.slot (R.child p j).positionsDomain l).val :=
  (Ordered.number R.positionsDomain).symm_apply_apply _

def retained :=
  Codec.nat.list.put ((R.child p j).positions.map
    (fun x => (Ordered.number R.positionsDomain x.val).val))

theorem code :
    Codec.nat.list.put (offsets (embed R p j)) = retained R p j := by
  unfold retained
  change _ = Codec.nat.list.put ((R.child p j).positionsDomain.points.map _)
  rw [← Ordered.listing,List.map_map]
  rfl

theorem anchor (l : Fin (Fintype.card (A.kept (p.atRow j)))) :
    mark R.positionsDomain R.domain v (embed R p j l) =
      mark (R.child p j).positionsDomain (R.child p j).domain v l := by
  unfold mark
  rw [slot_embed]
  rfl

end Child

end

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.EqualizerRAM

