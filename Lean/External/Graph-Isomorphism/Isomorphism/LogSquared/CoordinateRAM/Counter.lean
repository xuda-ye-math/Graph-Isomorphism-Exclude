module

public import GIReduce.LogSquared.Coordinates.MaskRead
public import Isomorphism.LogSquared.CoordinateRAM.Binomial
public import GIMachine.First.Image.Conditional
public import GIMachine.Graph.Rooted.Formula.Field

@[expose] public section

/-! # Store the remaining width, weight and rank in three registers -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.Quartic

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates.Native.Ranks
namespace DigitRead

def encode (s : Cursor) :=
  Codec.nat.put s.left ++ (Codec.nat.put s.need ++ (Codec.nat.put s.rank ++ []))

variable {s : α → Cursor}
structure Readable (Γ : Formula.Context α) (s : α → Cursor) : Prop where
  left : Num Γ (fun i => (s i).left)
  need : Num Γ (fun i => (s i).need)
  rank : Num Γ (fun i => (s i).rank)

theorem Readable.word (h : Readable Γ s) : Word Γ (fun i => encode (s i)) :=
  h.left.put.append (h.need.put.append (h.rank.put.append (Word.const Γ [])))

theorem unpack (h : Word Γ (fun i => encode (s i))) : Readable Γ s := by
  exact ⟨(h.field (Num.const Γ 0)).congr (fun _ => field_zero ..),
    (h.field (Num.const Γ 1)).congr (fun _ => (field_succ ..).trans (field_zero ..)),
    (h.field (Num.const Γ 2)).congr
      (fun _ => (field_succ ..).trans ((field_succ ..).trans (field_zero ..)))⟩

theorem zeros (h : Readable Γ s) :
    Word Γ (fun i => Binary.code (s i).zeros) := by
  let P := fun i => (s i).need ≤ (s i).left - 1
  have m := h.left.sub (Num.const Γ 1)
  apply cases_word (P := P) ((bit_isZero (h.need.sub m)).congr (fun _ =>
    congrArg bit (propext Nat.sub_eq_zero_iff_le)))
  · let e := @Subtype.val α P
    exact binomial (m.reindex e) (h.need.reindex e) (fun z => z.property)
  · apply (Word.const _ (Binary.code 0)).congr
    intro z
    exact congrArg Binary.code (Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge z.property)).symm

theorem hit (h : Readable Γ s) :
    Num Γ (fun i => bit (s i).hit) :=
  Binary.le (zeros h) (Binary.ofNum h.rank)

end DigitRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
