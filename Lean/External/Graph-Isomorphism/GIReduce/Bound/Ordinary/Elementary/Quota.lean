module

public import GIReduce.Bound.Ordinary.Elementary.Coordinates

@[expose] public section

/-!
# The order spent at a slot

The kernel of the projected factor map from B to U is exactly the
local elementary piece. Its order multiplies back to the order of
the lower projected factor, even for non-product denominators.
-/

namespace GI.Faithful.Ordinary.Elementary.Slots

open GI.Faithful.Layer
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d : ℕ} {j : Internal d} (F : Frame j) (B U : Slice j.base)
    [v : B.VectorLayer U] (hb : j.cover.denominator ≤ B.group) (i : Fin F.m)

def next : projected F B hb i →* projected F U (hb.trans v.strict.le) i :=
  ((B.passage U v.strict.le).comp (projected F B hb i).subtype).codRestrict _ fun y => by
    obtain ⟨g,rfl⟩ := coordinate_onto F B hb i y
    exact ⟨_,⟨g,rfl⟩,(passage B U hb _).symm⟩

theorem next_onto : Function.Surjective (next F B U hb i) := by
  intro y
  obtain ⟨g,rfl⟩ := coordinate_onto F U (hb.trans v.strict.le) i y
  exact ⟨coordinate F B hb i g,Subtype.ext (passage B U hb _)⟩

theorem mem_next (y : projected F B hb i) :
    y ∈ (next F B U hb i).ker ↔ y.val ∈ B.factor U := by
  rw [← B.kernel U v.strict.le,MonoidHom.mem_ker,MonoidHom.mem_ker]
  exact ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩

def pieceEquiv : piece F B U hb i ≃ (next F B U hb i).ker where
  toFun x := ⟨⟨x.val.toMul.val,(mem_piece F B U hb i _).mp x.property⟩,
    (mem_next F B U hb i _).mpr x.val.toMul.property⟩
  invFun y := ⟨Additive.ofMul ⟨y.val.val,(mem_next F B U hb i _).mp y.property⟩,
    (mem_piece F B U hb i _).mpr y.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem account :
    Nat.card (piece F B U hb i) * Nat.card (projected F U (hb.trans v.strict.le) i) =
      Nat.card (projected F B hb i) := by
  rw [Nat.card_congr (pieceEquiv F B U hb i),
    ← Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective _
      (next_onto F B U hb i)).toEquiv,← Subgroup.index_eq_card,Subgroup.card_mul_index]

theorem account_le :
    Nat.card (piece F B U hb i) * Nat.card (projected F U (hb.trans v.strict.le) i) ≤
      Nat.card (F.Part i) :=
  (account F B U hb i).le.trans (F.image_size _ i)

end GI.Faithful.Ordinary.Elementary.Slots
