module

public import GIMachine.First.Image.Lists

@[expose] public section

/-!
# Membership and inclusion from the right-to-left compressor

Prepending generators can only increase the length of a compressed
suffix. Equality holds exactly when the original suffix already generates
all the added elements. The test compares two unary length headers.
-/

noncomputable section

namespace GI.RAM.First.Image

open Formula
open GI.Faithful (Perm)

variable {G : Type} [Group G]

def bit (p : Prop) : ℕ := by
  classical
  exact if p then 1 else 0

@[simp] theorem bit_eq (p : Prop) : bit p = 1 ↔ p := by
  classical
  by_cases h : p <;> simp [bit,h]

@[simp] theorem bit_zero (p : Prop) : bit p = 0 ↔ ¬p := by
  classical
  by_cases h : p <;> simp [bit,h]

theorem bit_true {p : Prop} (h : p) : bit p = 1 := (bit_eq p).mpr h
theorem bit_false {p : Prop} (h : ¬p) : bit p = 0 := (bit_zero p).mpr h

theorem compressed_cons (x : G) (l : List G) :
    compressGenerators (x :: l) =
      if groupMember (compressGenerators l) x then compressGenerators l
      else x :: compressGenerators l := by
  rw [compressGenerators, compressWith]
  rfl

theorem suffix_length (l t : List G) :
    (compressGenerators t).length ≤ (compressGenerators (l ++ t)).length := by
  induction l with
  | nil => exact le_rfl
  | cons x l ih =>
    rw [List.cons_append, compressed_cons]
    split
    · exact ih
    · exact ih.trans (Nat.le_succ _)

theorem included_iff (l t : List G) :
    (compressGenerators (l ++ t)).length = (compressGenerators t).length ↔
      listGroup l ≤ listGroup t := by
  induction l with
  | nil =>
    simp [listGroup]
  | cons x l ih =>
    rw [List.cons_append, compressed_cons, listGroup_cons_le]
    by_cases h : groupMember (compressGenerators (l ++ t)) x = true
    · rw [ite_eq_left h, ih]
      apply iff_and_self.mpr
      intro hl
      rw [groupMember_spec, listGroup_compressGenerators, listGroup_append, sup_eq_right.mpr hl] at h
      exact h
    · rw [ite_eq_right h, List.length_cons]
      have := suffix_length l t
      apply iff_of_false (by omega)
      rintro ⟨hx,_⟩
      apply h
      rw [groupMember_spec, listGroup_compressGenerators, listGroup_append]
      exact (show listGroup t ≤ listGroup l ⊔ listGroup t from le_sup_right) hx

variable {α : Type} {Γ : Context α} {n : α → ℕ}
    {xs ys : (a : α) → List (Perm (n a))} {g : (a : α) → Perm (n a)}

theorem PermList.included (h : PermList Γ xs) (hy : PermList Γ ys) (hn : Num Γ n) :
    Num Γ (fun a => bit (listGroup (xs a) ≤ listGroup (ys a))) := by
  apply (((h.append hy).compressed hn).count.iteEq (hy.compressed hn).count
    (Num.const _ 1) (Num.const _ 0)).congr
  intro a
  split
  · exact (bit_true ((included_iff _ _).mp ‹_›)).symm
  · exact (bit_false (mt (included_iff _ _).mpr ‹_›)).symm

theorem PermList.member (h : PermList Γ xs) (hg : Scan.Table Γ g) (hn : Num Γ n) :
    Num Γ (fun a => bit (g a ∈ listGroup (xs a))) := by
  apply (((PermList.empty n).cons hg).included h hn).congr
  intro a
  rw [listGroup_cons_le]
  simp [listGroup]

end GI.RAM.First.Image
