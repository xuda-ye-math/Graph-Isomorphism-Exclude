module

public import GIReduce.Bound.Ordinary.Elementary.Coordinates.System
public import GIReduce.Bound.Ordinary.TopPrincipal.Alternating.Pieces

@[expose] public section

/-!
# One slot with optional alternating compression

On an uncompressed slot the identity map is the only projection.
The uniform label description uses a function out of the proof
that the slot is compressed. It is a singleton for an uncompressed
slot and otherwise equivalent to the alternating subset labels.
-/

noncomputable section

namespace GI.Vector.Coordinates

open Module

variable {F U : Type} [Field F] [AddCommGroup U] [Module F U]

abbrev identityPieces (F U : Type) [Field F] [AddCommGroup U] [Module F U] :
    Pieces F U where
  I := Unit
  W _ := U
  q _ := LinearMap.id
  onto _ := Function.surjective_id
  joint := fun _ _ h => congrFun h ()

structure Optional (P : Prop) (S : P → Alternating.Slot F U) where
  pieces : Pieces F U
  decode : pieces.I ≃ (∀ h : P, (S h).Label)
  yes : ∀ (h : P) a v, pieces.q a v = 0 ↔ (S h).pieces.q (decode a h) v = 0
  no : ¬P → ∀ a v, pieces.q a v = 0 ↔ v = 0

namespace Optional

variable {P : Prop} (S : P → Alternating.Slot F U)

def choose [Decidable P] : Optional P S := by
  by_cases h : P
  · exact {
      pieces := (S h).pieces
      decode :=
        { toFun := fun a _ => a
          invFun := fun f => f h
          left_inv := fun _ => rfl
          right_inv := fun f => funext fun _ => rfl }
      yes := fun _ _ _ => Iff.rfl
      no := fun e => (e h).elim }
  exact {
    pieces := identityPieces F U
    decode :=
      { toFun := fun _ e => (h e).elim
        invFun := fun _ => ()
        left_inv := fun _ => rfl
        right_inv := fun _ => funext fun e => (h e).elim }
    yes := fun e => (h e).elim
    no := fun _ _ _ => Iff.rfl }

variable {S} (D : Optional P S)

def read (h : P) : D.pieces.I ≃ (S h).Label :=
  D.decode.trans
    { toFun := fun f => f h
      invFun := fun a _ => a
      left_inv := fun _ => funext fun _ => rfl
      right_inv := fun _ => rfl }

theorem count (hu : 0 < finrank F U) : Fintype.card D.pieces.I ≤ finrank F U ^ 32 := by
  by_cases h : P
  · rw [Fintype.card_congr (D.read h)]
    exact (S h).count
  have : Subsingleton D.pieces.I :=
    ⟨fun a b => D.decode.injective (funext fun e => (h e).elim)⟩
  exact (Fintype.card_le_one_iff_subsingleton.mpr this).trans (Nat.one_le_pow _ _ hu)

end Optional
end GI.Vector.Coordinates
