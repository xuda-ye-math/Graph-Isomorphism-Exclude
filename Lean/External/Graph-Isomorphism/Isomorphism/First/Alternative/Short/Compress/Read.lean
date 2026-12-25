module

public import Isomorphism.First.Alternative.Short.Compress.Visible
public import GIMachine.First.Image.Lists

@[expose] public section

/-!
# Parsing and compressing counted permutation lists

A list occupies one count field and n+1 fields per permutation.
For a coset the immediately following permutation is copied unchanged.
The suffix after either record remains available for subsequent reads.
-/

noncomputable section

namespace GI.RAM.First.FourLists

open Formula GI.Faithful

variable {α : Type} {Γ : Context α} {n : α → ℕ}

theorem split_list (hn : Num Γ n) (xs : (a : α) → List (Perm (n a))) (tail : α → Bits)
    (h : Word Γ (fun a => (Codec.permutation (n a)).list.put (xs a) ++ tail a)) :
    Image.PermList Γ xs ∧ Word Γ tail := by
  have ht : Word Γ tail := by
    apply (h.afterFields (((hn.add (Num.const _ 1)).mul h.headField).add (Num.const _ 1))).congr
    intro a
    change afterFields ((Codec.nat.put (xs a).length ++
      (xs a).flatMap (Codec.permutation (n a)).put) ++ tail a)
      ((n a+1)*field ((Codec.nat.put (xs a).length ++
        (xs a).flatMap (Codec.permutation (n a)).put) ++ tail a) 0 + 1) = _
    rw [List.append_assoc,field_zero,Restrict.after_succ]
    exact Restrict.after_perms _ _ 0
  exact ⟨(Restrict.before_word h ht).congr (fun _ => Restrict.before_append _ _),ht⟩

theorem split_coset (hn : Num Γ n) (z : (a : α) → GeneratorCoset (Perm (n a)))
    (tail : α → Bits)
    (h : Word Γ (fun a => (Payload.cosetCodec (n a)).put (z a) ++ tail a)) :
    Word Γ (fun a => (Payload.cosetCodec (n a)).put (coset (z a))) ∧ Word Γ tail := by
  have h' : Word Γ (fun a => (Codec.permutation (n a)).list.put (z a).generators ++
      ((Codec.permutation (n a)).put (z a).rep ++ tail a)) :=
    h.congr (fun _ => List.append_assoc _ _ _)
  obtain ⟨hg,hr⟩ := split_list hn (fun a => (z a).generators)
    (fun a => (Codec.permutation (n a)).put (z a).rep ++ tail a) h'
  have ht : Word Γ tail := (hr.afterFields (hn.add (Num.const _ 1))).congr
    (fun a => Restrict.after_perm (z a).rep (tail a) 0)
  have hp : Word Γ (fun a => (Codec.permutation (n a)).put (z a).rep) :=
    (Restrict.before_word hr ht).congr (fun _ => Restrict.before_append _ _)
  exact ⟨Word.append (hg.compressed hn) hp,ht⟩

theorem fields (w : α → Payload) (h : Word Γ (fun a => (w a).encode)) :
    Word Γ (fun a => (compact (w a)).encode) := by
  have hn : Num Γ (fun a => (w a).degree) := h.headField.congr (fun _ => field_zero _ _)
  let pair := fun a => (Payload.cosetCodec (w a).degree).put (w a).data.2.2.1 ++
    (Payload.cosetCodec (w a).degree).put (w a).data.2.2.2
  let rest := fun a => (Codec.permutation (w a).degree).list.put (w a).data.2.1 ++ pair a
  have body : Word Γ (fun a => (Codec.permutation (w a).degree).list.put (w a).data.1 ++ rest a) :=
    (h.afterFields (Num.const _ 1)).congr (fun _ => Restrict.after_one _ _)
  obtain ⟨hg,hr⟩ := split_list hn (fun a => (w a).data.1) rest body
  obtain ⟨hd,hc⟩ := split_list hn (fun a => (w a).data.2.1) pair hr
  obtain ⟨hl,hb⟩ := split_coset hn (fun a => (w a).data.2.2.1)
    (fun a => (Payload.cosetCodec (w a).degree).put (w a).data.2.2.2) hc
  have hu := (split_coset hn (fun a => (w a).data.2.2.2) (fun _ => [])
    (hb.congr (fun _ => (List.append_nil _).symm))).1
  exact hn.put.append (Word.append (hg.compressed hn) (Word.append (hd.compressed hn)
    (hl.append hu)))

end GI.RAM.First.FourLists
