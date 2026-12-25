module

public import GIMachine.First.Quartic.Restriction.Rows

@[expose] public section

/-!
# Reading an entry of a rectangular matrix

Skip a row using the number of columns, including when the two dimensions
differ. No permutation of rows is imposed by the reader.
-/

namespace GI.RAM.First.Quartic.Restriction

open GI.Tables GI.Tables.Label
open GI.Faithful (Numbered Perm)

variable {H I J : Type} [Group H] {d p n m : ℕ} (R : Numbered d p H)
    (L : Side H I) (B : Side H J) (c : Grid H I J)

theorem matrix_vector :
    matrix R L B c =
      (((Faithful.Payload.cosetCodec p).option.vector B.rows.length).vector L.rows.length).put
        (fun i j => (c (L.rows.get i) (B.rows.get j)).map (GeneratorCoset.project R.action)) := by
  let proj := fun i j => (c i j).map (GeneratorCoset.project R.action)
  have h := List.ofFn_getElem_eq_map L.rows (fun i j => proj i (B.rows.get j))
  simp only [List.get_eq_getElem] at h
  simp only [matrix, Codec.vector, Codec.via, Codec.list, List.get_eq_getElem, proj] at *
  rw [h]
  simp only [List.flatMap_map, List.length_map]
  congr 1
  apply List.flatMap_congr
  intro i _
  rw [List.ofFn_getElem_eq_map B.rows (proj i),List.flatMap_map,List.length_map]

theorem cell_read (i : Fin L.rows.length) (j : Fin B.rows.length) :
    Restrict.cell p B.rows.length (matrix R L B c) i.val j.val =
      cell R (c (L.rows.get i) (B.rows.get j)) := by
  let f := fun i j => (c (L.rows.get i) (B.rows.get j)).map (GeneratorCoset.project R.action)
  obtain ⟨tail, e⟩ := ((Restrict.skips_cell p).vector B.rows.length).suffix f [] i
  rw [List.append_nil] at e
  unfold Restrict.cell
  rw [matrix_vector,e]
  exact (Restrict.skips_cell p).record _ tail j

section

open Formula

variable {α : Type} {Γ : Context α} {H I J : α → Type} [∀ a, Group (H a)]
    {d p : α → ℕ} {R : ∀ a, Numbered (d a) (p a) (H a)}
    {L : ∀ a, Side (H a) (I a)} {B : ∀ a, Side (H a) (J a)}
    {c : ∀ a, Grid (H a) (I a) (J a)}
theorem cell_word (hp : Num Γ p) (hb : Num Γ (fun a => (B a).rows.length))
    (hc : Word Γ (fun a => matrix (R a) (L a) (B a) (c a)))
    {i : ∀ a, Fin (L a).rows.length} {j : ∀ a, Fin (B a).rows.length}
    (hi : Num Γ (fun a => (i a).val)) (hj : Num Γ (fun a => (j a).val)) :
    Word Γ (fun a => cell (R a) (c a ((L a).rows.get (i a)) ((B a).rows.get (j a)))) :=
  (Restrict.cell_word hp hb hc hi hj).congr (fun _ => cell_read ..)

end

end GI.RAM.First.Quartic.Restriction
