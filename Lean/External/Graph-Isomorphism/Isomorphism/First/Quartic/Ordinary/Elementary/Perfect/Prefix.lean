module

public import GIMachine.Quartic.Aligned.Common.Response
public import Isomorphism.First.Quartic.Ordinary.Elementary.Words

@[expose] public section

/-!
# Decoding the perfect seed before the task

The two generator lists have no outer delimiter. A nonempty lower
list displays the degree in its first permutation. If the lower list
is empty, the field after the upper count is still the degree, even
when both lists are empty, because the seed itself is compulsory.
-/

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Perfect

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful

def prefixWord {n : ℕ} (l u : List (Perm n)) (z : Perm n) (t : Bits) : Bits :=
  let c := Codec.permutation n
  c.list.put l ++ (c.list.put u ++ (c.put z ++ t))

private theorem perm_field {n : ℕ} (z : Perm n) (t : Bits) :
    field ((Codec.permutation n).put z ++ t) 0 = n := by
  rw [permutation_fields,tableValues,fields_cons,List.append_assoc,field_zero]

private theorem first_field {n : ℕ} (l : List (Perm n)) (z : Perm n) (t : Bits) :
    field ((Codec.permutation n).list.put l ++ ((Codec.permutation n).put z ++ t)) 1 = n := by
  cases l with
  | nil =>
    change field (Codec.nat.put 0 ++ ((Codec.permutation n).put z ++ t)) 1 = _
    rw [field_succ,perm_field]
  | cons y ys =>
    change field ((Codec.nat.put (ys.length+1) ++
      ((Codec.permutation n).put y ++ ys.flatMap (Codec.permutation n).put)) ++ _) 1 = _
    rw [List.append_assoc,field_succ,List.append_assoc,perm_field]

theorem degree_eq {n : ℕ} (l u : List (Perm n)) (z : Perm n) (t : Bits) :
    let w := prefixWord l u z t
    (if field w 0 = 0 then field w 2 else field w 1) = n := by
  let c := Codec.permutation n
  let rest := c.list.put u ++ (c.put z ++ t)
  cases l with
  | nil =>
    change (if field (Codec.nat.put 0 ++ rest) 0 = 0 then
      field (Codec.nat.put 0 ++ rest) 2 else field (Codec.nat.put 0 ++ rest) 1) = n
    rw [field_zero,ite_eq_left rfl,field_succ]
    exact first_field u z t
  | cons y ys =>
    let tail := c.put y ++ ys.flatMap c.put
    let head := Codec.nat.put (ys.length+1)
    change (if field ((head ++ tail) ++ rest) 0 = 0 then
      field ((head ++ tail) ++ rest) 2 else field ((head ++ tail) ++ rest) 1) = n
    rw [List.append_assoc,field_zero,ite_eq_right (Nat.succ_ne_zero _),field_succ]
    unfold tail
    rw [List.append_assoc,perm_field]

variable {α : Type} {Γ : Formula.Context α} {n : α → ℕ} (l u : ∀ i, List (Perm (n i)))
    (z : ∀ i, Perm (n i)) (t : α → Bits)

theorem read_prefix (h : Word Γ (fun i => prefixWord (l i) (u i) (z i) (t i))) :
    Num Γ n ∧ PermList Γ l ∧ PermList Γ u ∧ Scan.Table Γ z ∧ Word Γ t := by
  have hn : Num Γ n :=
    (h.headField.iteEq (Num.const Γ 0) (h.field (Num.const Γ 2)) (h.field (Num.const Γ 1))).congr
      (fun i => degree_eq (l i) (u i) (z i) (t i))
  let rest := fun i => (Codec.permutation (n i)).put (z i) ++ t i
  obtain ⟨lo,r⟩ := GI.RAM.Quartic.Aligned.Common.split_list l
    (fun i => (Codec.permutation (n i)).list.put (u i) ++ rest i) hn h
  obtain ⟨hi,r'⟩ := GI.RAM.Quartic.Aligned.Common.split_list u rest hn r
  have ht : Word Γ t :=
    (r'.afterFields (hn.add (Num.const Γ 1))).congr (fun i => Restrict.after_perm (z i) (t i) 0)
  exact ⟨hn,lo,hi,(Restrict.before_word r' ht).congr
    (fun i => Restrict.before_append _ (t i)),ht⟩

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Perfect
