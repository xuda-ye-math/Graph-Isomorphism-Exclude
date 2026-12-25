module

public import GIMachine.First.Restrict.Select
public import GIMachine.First.Quartic.LabelScheme.Roster
public import GIReduce.Graph.Recovery.Square

@[expose] public section

/-!
# Access to either adjacency list on the original input word
-/

namespace GI.RAM.Recovery
open Formula First.Restrict First.Image First.Quartic.LabelScheme

def skipRow (w : Bits) := afterFields w (field w 0 + 1)

theorem skips_row (n : ℕ) : Skips (Codec.label n).list skipRow := by
  intro l tail
  change skipRow ((Codec.nat.put l.length ++ l.flatMap (Codec.label n).put) ++ tail) = _
  rw [List.append_assoc,skipRow,field_zero,after_succ]
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.flatMap_cons,List.append_assoc,List.length_cons]
    exact (after_succ (x.val+1) _ _).trans ih

variable {α : Type} {Γ : Context α} {w : α → Bits} {k n : α → ℕ}

theorem suffix_word (hw : Word Γ w) (hk : Num Γ k) :
    Word Γ (fun a => vectorSuffix skipRow (w a) (k a)) := by
  let v := fun a m => skipRow^[m] (afterFields (w a) 1)
  let Δ := (Γ.reindex (@Prod.fst α ℕ)).adjoin (fun z => v z.1 z.2)
  apply Word.iterate (v := v) (hw.afterFields (Num.const _ 1)) hk _ hw.length
  · intro a m _
    exact (iter_length (f := skipRow) (fun _ => afterFields_length _ _) _ m).trans
      (afterFields_length _ _)
  · have u : Word Δ (fun z => v z.1 z.2) := Word.input Δ none
    exact (u.afterFields (u.headField.add (Num.const _ 1))).congr
      (fun _ => (Function.iterate_succ_apply' skipRow _ _).symm)

variable {r s : ∀ a, Rows (n a)}

theorem input_words (hw : Word Γ (fun a => encodeInput (r a) (s a))) :
    Num Γ n ∧ Word Γ (fun a => (Codec.rows _).put (r a)) ∧
    Word Γ (fun a => (Codec.rows _).put (s a)) := by
  have hn : Num Γ n := hw.headField.congr (fun _ => field_zero _ _)
  have hp : Word Γ (fun a => (Codec.rows _).put (r a) ++ (Codec.rows _).put (s a)) :=
    (hw.afterFields (Num.const _ 1)).congr (fun _ => after_one _ _)
  have hs : Word Γ (fun a => (Codec.rows _).put (s a)) :=
    (suffix_word hp hn).congr (fun a => (skips_row _).vector _ (r a) _)
  exact ⟨hn,(before_word hp hs).congr (fun _ => before_append _ _),hs⟩

theorem edge_num {i j : ∀ a, Fin (n a)} (hr : Word Γ (fun a => (Codec.rows _).put (r a)))
    (hi : Num Γ (fun a => (i a).val)) (hj : Num Γ (fun a => (j a).val)) :
    Num Γ (fun a => bit (j a ∈ r a (i a))) := by
  let row := fun a => vectorSuffix skipRow ((Codec.rows _).put (r a)) (i a).val
  have hr' : Word Γ row := suffix_word hr hi
  have eq (a) : ∃ tail, row a = (Codec.label _).list.put (r a (i a)) ++ tail := by
    simpa [row,Codec.rows] using (skips_row _).suffix (r a) [] (i a)
  let len := fun a => field (row a) 0
  have test := bit_exists (q := fun a u => field (row a) (u.val+1) = (j a).val+1)
    (show Num Γ len from hr'.headField)
    (bit_eq_num ((hr'.liftFin len).field ((Num.finIndex Γ len).add (Num.const _ 1)))
      ((hj.add (Num.const Γ 1)).liftFin len))
  apply test.congr
  intro a
  obtain ⟨tail,he⟩ := eq a
  let l := r a (i a)
  change row a = (Codec.nat.put l.length ++ l.flatMap (Codec.label _).put) ++ tail at he
  rw [List.append_assoc] at he
  have hl : len a = l.length := by unfold len; rw [he,field_zero]
  have value (k : ℕ) (hk : k < l.length) :
      field (row a) (k+1) = l[k].val+1 := by
    rw [he,field_succ]
    let vals := l.map fun x => x.val+1
    obtain ⟨front,rest,hf,hv⟩ := fields_at vals k (by simpa [vals] using hk)
    have heq : l.flatMap (Codec.label _).put = fields vals := by
      unfold vals fields; rw [List.flatMap_map]; rfl
    rw [heq,hv,List.append_assoc,List.append_assoc,field_of_eq rfl hf]
    simp [vals]
  congr 1
  apply propext
  constructor
  · rintro ⟨k,hk⟩
    have hlt : k.val < l.length := by rw [← hl]; exact k.isLt
    rw [value _ hlt] at hk
    exact List.mem_iff_getElem.mpr ⟨_,hlt,Fin.ext (Nat.succ.inj hk)⟩
  · intro h
    obtain ⟨k,hk,hval⟩ := List.mem_iff_getElem.mp (show j a ∈ l from h)
    exact ⟨⟨k,by omega⟩,(value k hk).trans (by rw [hval])⟩

end GI.RAM.Recovery
