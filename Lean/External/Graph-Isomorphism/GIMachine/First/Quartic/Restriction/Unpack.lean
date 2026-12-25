module

public import GIMachine.First.Quartic.Restriction.Rows

@[expose] public section

/-!
# Indexed access to ordered replies

The framing protocol has no count prefix. The count comes from the two
side lists, and the offset of a requested pair is computed in row order.
-/

namespace GI.RAM.First.Quartic.Restriction

open Formula

def skip (w : Bits) := (afterFields w 1).drop (field w 0)

theorem skip_length (w : Bits) : (skip w).length ≤ w.length := by
  rw [skip,List.length_drop]
  exact (Nat.sub_le _ _).trans (afterFields_length _ _)

theorem skip_frame (x y : Bits) : skip (Driver.frame x ++ y) = y := by
  rw [skip, Driver.frame_word, List.append_assoc, Restrict.after_one, field_zero,List.drop_left]

theorem skip_frames {I : Type} (l : List I) (f : I → Bits) (tail : Bits) :
    skip^[l.length] ((l.flatMap fun i => Driver.frame (f i)) ++ tail) = tail := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.length_cons,Function.iterate_succ_apply,List.flatMap_cons,List.append_assoc,
      skip_frame,ih]

theorem split_list {I : Type} (l : List I) (i : Fin l.length) :
    ∃ u v, u.length = i.val ∧ l = u ++ l.get i :: v := by
  refine ⟨l.take i.val, l.drop (i.val + 1), List.length_take_of_le i.isLt.le, ?_⟩
  have h := List.take_append_drop i.val l
  rw [List.drop_eq_getElem_cons i.isLt] at h
  exact h.symm

theorem split_product {I J : Type} (l : List I) (b : List J) (i : Fin l.length) (j : Fin b.length) :
    ∃ u v, u.length = i.val * b.length + j.val ∧
      l ×ˢ b = u ++ (l.get i,b.get j) :: v := by
  obtain ⟨u,v,hu,hl⟩ := split_list l i
  obtain ⟨s,t,hs,hb⟩ := split_list b j
  let f : J → I × J := Prod.mk (l.get i)
  refine ⟨(u ×ˢ b) ++ s.map f, t.map f ++ (v ×ˢ b), ?_, ?_⟩
  · rw [List.length_append,List.length_product,List.length_map,hu,hs]
  have h : l ×ˢ b = (u ×ˢ b) ++ (b.map f ++ (v ×ˢ b)) := by
    conv => lhs; rw [hl]
    simp only [SProd.sprod,List.product,List.flatMap_append,List.flatMap_cons,f]
  have e : b.map f = s.map f ++ f (b.get j) :: t.map f := by
    conv => lhs; rw [hb]
    rw [List.map_append,List.map_cons]
  rw [h,e,List.append_assoc,List.append_assoc,List.cons_append]

variable {α : Type} {Γ : Context α} {w : α → Bits} {i : α → ℕ}

theorem skip_word (hw : Word Γ w) : Word Γ (fun a => skip (w a)) :=
  (hw.afterFields (Num.const _ 1)).drop hw.headField

theorem skip_many (hw : Word Γ w) (hi : Num Γ i) :
    Word Γ (fun a => skip^[i a] (w a)) := by
  let v := fun a n => skip^[n] (w a)
  let Δ := (Γ.reindex (@Prod.fst α ℕ)).adjoin (fun z => v z.1 z.2)
  apply Word.iterate (v := v) hw hi _ hw.length
  · exact fun a n _ => Restrict.iter_length skip_length (w a) n
  · exact (skip_word (Word.input Δ none)).congr fun _ =>
      (Function.iterate_succ_apply' ..).symm

theorem unpack {I J : Type} (l : List I) (b : List J) (f : I → J → Bits)
    (i : Fin l.length) (j : Fin b.length) :
    ∃ tail, skip^[i.val * b.length + j.val]
      ((l ×ˢ b).flatMap fun ij => Driver.frame (f ij.1 ij.2)) =
      First.Labels.pair (f (l.get i) (b.get j)) tail := by
  obtain ⟨u,v,hu,h⟩ := split_product l b i j
  let g := fun ij : I × J => f ij.1 ij.2
  refine ⟨v.flatMap fun ij => Driver.frame (g ij), ?_⟩
  rw [h,List.flatMap_append,← hu,skip_frames u g,List.flatMap_cons,Driver.frame_word]
  rfl

theorem unpack_word {I J : α → Type} {l : ∀ a, List (I a)} {b : ∀ a, List (J a)}
    {f : ∀ a, I a → J a → Bits}
    (h : Word Γ (fun a => (l a ×ˢ b a).flatMap fun ij => Driver.frame (f a ij.1 ij.2)))
    (hb : Num Γ (fun a => (b a).length))
    {i : ∀ a, Fin (l a).length} {j : ∀ a, Fin (b a).length}
    (hi : Num Γ (fun a => (i a).val)) (hj : Num Γ (fun a => (j a).val)) :
    Word Γ (fun a => f a ((l a).get (i a)) ((b a).get (j a))) := by
  choose tail eq using fun a => unpack (l a) (b a) (f a) (i a) (j a)
  exact (First.Labels.readPair ((skip_many h ((hi.mul hb).add hj)).congr eq)).1

end GI.RAM.First.Quartic.Restriction
