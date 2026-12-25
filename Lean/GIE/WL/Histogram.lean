module

public import GIE.Triples.Stable
public import GIE.WL.Radix

@[expose] public section

/-! # The program histograms count exactly the entries in a joint replacement list -/

noncomputable section
namespace GIE.WL

open GIE.Closure GIE.Triples GIE.Boundary GIE.Pieces
open scoped Classical

variable {n : ℕ} {A : Cut n} {c : Dye n} {w : Site n}

def encoded (A : Cut n) (c : Dye n) (w : Site n) (z : Subtype A.rest) :=
  pack (width n) (c (z,w.2.1,w.2.2)) (c (w.1,z,w.2.2)) (c (w.1,w.2.1,z))

def table (A : Cut n) (c : Dye n) (w : Site n) := rows (encoded A c w)

private theorem restrict (P : Fin n → Prop) :
    amount (fun z : Subtype A.rest => P z) = amount (fun z => A.rest z ∧ P z) :=
  Nat.card_congr (show {z : Subtype A.rest // P z} ≃ {z // A.rest z ∧ P z} from
    ⟨fun z => ⟨z.val.val,z.val.property,z.property⟩,
     fun z => ⟨⟨z.val,z.property.1⟩,z.property.2⟩,fun _ => rfl,fun _ => rfl⟩)

theorem entries (A : Cut n) (h : ∀ v, c v < width n) (w : Site n) (i : ℕ) :
    (table A c w).count i =
    freq A c w (i / (width n * width n)) ((i / width n) % width n) (i % width n) := by
  rw [table,count_rows]
  simp only [encoded,decode (h _) (h _)]
  unfold freq
  rw [← restrict]

theorem key_count (A : Cut n) (h : ∀ v, c v < width n) (w : Site n) (i : ℕ) :
    key A 1 c w (i+1) = n - (table A c w).count i := by
  rw [entries A h]
  rfl

theorem at_most (A : Cut n) (c : Dye n) (w : Site n) (i : ℕ) :
    (table A c w).count i ≤ n := by
  apply List.count_le_length.trans
  rw [table,rows_length]
  simpa using Fintype.card_le_of_injective
    (fun u : Subtype A.rest => (u.val : Fin n)) Subtype.val_injective

theorem in_range (h : ∀ v, c v < width n) {i : ℕ} (hi : 0 < (table A c w).count i) :
    i + 1 < span n := by
  obtain ⟨z,rfl⟩ := occurs (encoded A c w) i hi
  have v : encoded A c w z < width n * (width n * width n) :=
    pack_bound (h _) (h _) (h _)
  unfold span
  omega

end GIE.WL
