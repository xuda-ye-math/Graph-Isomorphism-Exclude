module

public import GIMachine.Quartic.Aligned.Common.Decoder

@[expose] public section

/-!
# Formula for decoding a paired answer

A negative response is copied. On a positive response, the decoder
extracts the first permutation block, translates the representative
on the right, and applies the ordered compressor to the projected list.
-/

namespace GI.RAM.Quartic.Aligned.Common

open Formula First First.Image GI.Faithful GI.Tables

variable {α : Type} {Γ : Context α} (z : α → Decoder)

theorem decode_some (w : ∀ a, GeneratorCoset (z a).K)
    (hd : Num Γ (fun a => (z a).width))
    (hu : Scan.Table Γ (fun a => (z a).rep))
    (hw : Word Γ (fun a => response (z a).cover (some (w a)))) :
    Word Γ (fun a => (z a).decodeOutput (some (w a))) := by
  have e := read_some (ρ := fun a => (z a).cover) (g := w) (hd.add hd) hw
  have l := Atom.Pointwise.left_list (fun a => (w a).generators)
    (fun a => (z a).view.comp (z a).fst) (fun a => (z a).cover)
    hd hd e.1 (fun a => (z a).cover_first)
  have r := Atom.Pointwise.left_table (m := fun a => (z a).width)
    (p := fun a => (z a).view ((z a).fst (w a).rep))
    hd e.2 (fun a => (z a).cover_first (w a).rep)
  exact ((Word.const _ [true]).append (Word.append (l.compressed hd)
    (r.mul hu hd))).congr (fun a => ((z a).output_some (w a)).symm)

theorem decode_word (w : ∀ a, Answer (z a).K)
    (h : Word Γ (fun a => (z a).decodeInput (w a))) :
    Word Γ (fun a => (z a).decodeOutput (w a)) := by
  obtain ⟨hn,tail⟩ := Fields.split (w := fun a => Codec.nat.put (z a).width)
    (tail := fun a => Driver.frame ((Codec.permutation (z a).width).put (z a).rep)
      ++ response (z a).cover (w a)) h
  obtain ⟨hu,hg⟩ := Fields.split
    (w := fun a => (Codec.permutation (z a).width).put (z a).rep)
    (tail := fun a => response (z a).cover (w a)) tail
  apply cases_word (P := fun a => w a = none) (response_empty hg)
  · apply (Word.const _ [false]).congr
    intro a
    exact congrArg (z a.val).decodeOutput a.property.symm
  let e := @Subtype.val α (fun a => ¬w a = none)
  let g := fun a : {a // ¬w a = none} => (w a.val).get (Option.ne_none_iff_isSome.mp a.property)
  have he (a : {a // ¬w a = none}) : some (g a) = w a.val := Option.some_get _
  have h' := (hg.reindex e).congr (fun a => congrArg (response (z a.val).cover) (he a).symm)
  exact (decode_some (fun a => z (e a)) g ((nat_num hn).reindex e)
    (hu.reindex e) h').congr (fun a => congrArg (z a.val).decodeOutput (he a))

end GI.RAM.Quartic.Aligned.Common
