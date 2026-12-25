module

public import GIReduce.Vector.Homogeneous.Enumeration.Terminal.Chief.Route

@[expose] public section

/-!
# One native route for a mixed ambient element

The representative words run between the two orbit transports.
A large factor remains in place and receives its own stationary word.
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

namespace Routing

def word (i : C.activeSlots) : N.G :=
  if hb : z.split.large i then (h.big ⟨i,hb⟩).val else
    let a : z.Small := ⟨i,hb⟩
    (z.orbit.transport (z.source w a)).val⁻¹ * (h.small a).val * (z.orbit.transport a).val

theorem small_word (a : z.Small) : h.word a.val =
    (z.orbit.transport (z.source w a)).val⁻¹ * (h.small a).val * (z.orbit.transport a).val :=
  dite_eq_right a.property

theorem big_word (b : z.Big) : h.word b.val = (h.big b).val := dite_eq_left b.property

theorem transport (a : z.Small) :
    (z.orbit.transport (z.source w a)).val * h.word a.val =
      (h.small a).val * (z.orbit.transport a).val := by
  rw [h.small_word,← mul_assoc,mul_inv_cancel_left]

theorem place (i : C.activeSlots) :
    C.activePerm (h.word i) i = Perm.ofSubtype (z.source w) i := by
  by_cases hi : z.split.large i
  · let b : z.Big := ⟨i,hi⟩
    rw [Perm.ofSubtype_apply_of_not_mem (p := fun x => ¬ z.split.large x) (z.source w) (not_not.mpr hi)]
    exact (congrArg (fun g => C.activePerm g i) (h.big_word b)).trans (C.slot_fixed i (h.big b))
  let a : z.Small := ⟨i,hi⟩
  rw [Perm.ofSubtype_apply_of_mem (p := fun x => ¬ z.split.large x) (z.source w) hi]
  apply (C.activePerm (z.orbit.transport (z.source w a)).val).injective
  have e (x : z.Small) :
      C.activePerm (z.orbit.transport x).val x.val = (z.representative x).val :=
    congrArg Subtype.val (z.orbit.kind_target x)
  change C.activePerm (z.orbit.transport (z.source w a)).val
      (C.activePerm (h.word a.val) a.val) =
    C.activePerm (z.orbit.transport (z.source w a)).val (z.source w a).val
  rw [← Perm.mul_apply,← map_mul,h.transport,map_mul,Perm.mul_apply,e,e,C.slot_fixed]
  exact congrArg (fun j => (z.orbit.embed j).val) (z.table.sources_kind w a).symm

def route : Route C.activePerm where
  source := Perm.ofSubtype (z.source w)
  letter := h.word
  place := h.place

theorem small_letter (a : z.Small) : h.route.letter a.val =
    (z.orbit.transport (z.source w a)).val⁻¹ * (h.small a).val * (z.orbit.transport a).val :=
  h.small_word a

theorem big_letter (b : z.Big) : h.route.letter b.val = (h.big b).val := h.big_word b

theorem small_source (a : z.Small) : h.route.source a.val = (z.source w a).val :=
  Perm.ofSubtype_apply_coe _ _

theorem big_source (b : z.Big) : h.route.source b.val = b.val :=
  Perm.ofSubtype_apply_of_not_mem _ (not_not.mpr b.property)

end Routing
end AtomRow
end GI.Vector.Affine.Frame.Chief

end
