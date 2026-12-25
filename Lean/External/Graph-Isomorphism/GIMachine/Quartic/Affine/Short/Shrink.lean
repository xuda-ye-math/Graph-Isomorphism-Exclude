module

public import GIMachine.Quartic.Affine.Short.Swaps
public import GIMachine.First.Compress.Interface

@[expose] public section

/-!
# Building the compressed intersection packet

The ambient swap list and the two arbitrary cosets are compressed
independently. The representatives remain unchanged. The empty
denominator is written between the ambient list and the two cosets.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.ShortDomain

open Formula Image GI.Faithful

def pair {n : ℕ} (s t : GeneratorCoset (Perm n)) :=
  Codec.nat.put n ++ ((Payload.cosetCodec n).put s ++ (Payload.cosetCodec n).put t)

variable {α : Type} {Γ : Context α} {n : α → ℕ}
    (s t : ∀ a, GeneratorCoset (Perm (n a)))

theorem read (h : Word Γ (fun a => pair (s a) (t a))) :
    Num Γ n ∧ Word Γ (fun a => (Payload.cosetCodec (n a)).put (s a)) ∧
    Word Γ (fun a => (Payload.cosetCodec (n a)).put (t a)) := by
  have hn : Num Γ n := h.headField.congr fun _ => field_zero _ _
  have both : Word Γ (fun a => (Payload.cosetCodec (n a)).put (s a) ++
      (Payload.cosetCodec (n a)).put (t a)) :=
    (h.afterFields (Num.const Γ 1)).congr fun _ => Restrict.after_one _ _
  have right : Word Γ (fun a => (Payload.cosetCodec (n a)).put (t a)) :=
    (Restrict.dropCell_word hn ((Word.bit Γ true).append both)).congr fun a =>
      Restrict.skips_cell (n a) (some (s a)) _
  exact ⟨hn,(Restrict.before_word both right).congr fun _ => Restrict.before_append _ _,right⟩

theorem shrink (hn : Num Γ n) (h : Word Γ (fun a => (Payload.cosetCodec (n a)).put (s a))) :
    Word Γ (fun a => (Payload.cosetCodec (n a)).put
      ⟨compressGenerators (s a).generators,(s a).rep⟩) := by
  have r := Restrict.compact_word (r := fun a => some (s a)) hn ((Word.bit Γ true).append h)
  exact (r.drop (Num.const Γ 1)).congr fun _ => rfl

theorem prepare (h : Word Γ (fun a => pair (s a) (t a))) :
    Word Γ (fun a => Compress.target (Tables.swaps (n a)) (s a) (t a)) := by
  obtain ⟨hn,hs,ht⟩ := read s t h
  have ambient := (swaps hn).compressed hn
  exact hn.put.append (Word.append ambient (Word.append (PermList.empty n)
    ((shrink s hn hs).append (shrink t hn ht))))

end GI.RAM.First.Quartic.Inflation.Affine.ShortDomain
